#!/usr/bin/env python3
"""Audit the built Kirchhoff library and print a deterministic TSV inventory.

Run after a fresh 'lake build'. The default includes private declarations and
generated helpers. --public-theorems filters the output after the full audit.
A release check should also pass --require-target. That checks the signature
of the string theorem and the source digests of the reviewed statements.
Build freshness, independent kernel replay and mathematical review are separate.

Rows are keyed by (source, declaration), since separate modules can generate
equation lemmas with the same kernel name. The last two TSV fields are compact
JSON arrays. direct_local lists project references in the type and body, plus
constructors of inductives, excluding self references. axioms gives the full
transitive set, including dependencies from outside this project. Visibility
uses Lean's private-name and internal-detail predicates.
"""

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
LIB = Path(".lake/build/lib/lean")
# Changing the statement requires rechecking the correspondence in docs/statement.md.
REVIEWED_STATEMENTS = {
    "Kirchhoff/Statement.lean": "95ec97c822364387c2e2979d192603a3ba39f6cce02c184670c584c19fbb76cd",
    "Kirchhoff/Analysis/Strengthened.lean": "66b925263fa1b4b91b4c77ce9a337e8d2632167283429af5cbcbfd4be22934df",
    "Kirchhoff/Second/Claims.lean": "73592535fff8c3ec572923aac7a4824ecda8a290f2ffddd8673ebf13bef4801b",
    "Kirchhoff/Spectral.lean": "9debfff0be9779a6359b1668404e3aa9a5779c97b09a3c5042df72d01cc5e5c0",
    "Kirchhoff/Domains/Blowup.lean": "fbb899cce5082012b8df573ae4bed36418542f4ad8b9fce5474f365c45818d97",
}
COLUMNS = ("source", "module", "declaration", "kind", "visibility", "direct_local", "axioms")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
KINDS = {"definition", "theorem", "opaque", "quotient", "inductive", "constructor", "recursor"}
VISIBILITIES = {"public", "internal", "private"}

# Check source constructs that might disappear before serialization, e.g.
# discarded examples and options. The dependency audit runs independently.
BLOCKED = frozenset("""
    axiom sorry sorryAx admit native_decide native nativeEqTrue bv_decide
    ofReduceBool ofReduceNat skipKernelTC unsafe unsafeCast implemented_by
    extern run_tac run_cmd run_elab elab elab_rules macro macro_rules
    initialize builtin_initialize
""".split())
TOKEN = re.compile(r"""--[^\n]*|/-|"(?:[^"\\]|\\.)*"|"|\w[\w'!?]*""", re.DOTALL)
DELIMITER = re.compile(r"/-|-/")


def check_source(path):
    """Scan Lean tokens outside line comments, nested block comments and strings."""
    text = path.read_text(encoding="utf-8")
    pos = 0
    while match := TOKEN.search(text, pos):
        token = match.group()
        pos = match.end()
        if token == "/-":
            depth = 1
            for delim in DELIMITER.finditer(text, pos):
                depth += 1 if delim.group() == "/-" else -1
                if depth == 0:
                    pos = delim.end()
                    break
            else:
                raise ValueError(f"{path} has an unclosed block comment")
        elif token == '"':
            raise ValueError(f"{path} has an unclosed string")
        elif token in BLOCKED:
            line = 1 + text.count("\n", 0, match.start())
            raise ValueError(f"{path}:{line} contains forbidden token {token!r}")


def sources(root):
    """Include every source module under the library root, even an empty one."""
    result = {}
    for path in [root / "Kirchhoff.lean", *sorted((root / "Kirchhoff").rglob("*.lean"))]:
        check_source(path)
        relative = path.relative_to(root)
        name = ".".join(relative.with_suffix("").parts)
        if name in result:
            raise ValueError(f"ambiguous module {name}")
        result[name] = relative.as_posix()
    return result


def check_statement(root):
    for relative, expected in REVIEWED_STATEMENTS.items():
        digest = hashlib.sha256((root / relative).read_bytes()).hexdigest()
        if digest != expected:
            raise ValueError(f"{relative} differs from the reviewed source ({digest})")


def dump_list(values):
    return json.dumps(sorted(set(values)), ensure_ascii=False, separators=(",", ":"))


def inventory(data, manifest):
    """Check module coverage, transport completeness, names and the axiom list."""
    sizes = {}
    counts = Counter()
    rows = {}
    names = set()
    dependencies = set()
    for line in data.split("\n"):
        if not line:
            continue
        try:
            fields = json.loads(line)
        except json.JSONDecodeError as exc:
            raise ValueError(f"unexpected Lean output {line[:300]!r}") from exc
        if not isinstance(fields, list) or len(fields) not in (2, 6):
            raise ValueError("invalid audit record")
        if len(fields) == 2:
            module, size = fields
            if module in sizes or not isinstance(size, int) or size < 0:
                raise ValueError(f"invalid module record for {module!r}")
            sizes[module] = size
            continue
        module, name, kind, visibility, direct, axioms = fields
        if module not in manifest:
            raise ValueError(f"declaration {name} belongs to unexpected module {module}")
        if not name or any(c in name for c in "\t\n\r") or (module, name) in rows:
            raise ValueError(f"invalid or duplicate declaration {name!r} in {module}")
        if kind not in KINDS or visibility not in VISIBILITIES:
            raise ValueError(f"invalid classification for {name}")
        if not isinstance(direct, list) or not isinstance(axioms, list):
            raise ValueError(f"missing dependency data for {name}")
        if extra := set(axioms) - ALLOWED:
            raise ValueError(f"{name} uses forbidden axioms {sorted(extra)}")
        rows[module, name] = (
            manifest[module], module, name, kind, visibility, dump_list(direct), dump_list(axioms)
        )
        names.add(name)
        dependencies.update(direct)
        counts[module] += 1
    if sizes.keys() != manifest.keys():
        missing = sorted(manifest.keys() - sizes.keys())
        extra = sorted(sizes.keys() - manifest.keys())
        raise ValueError(f"module mismatch, missing {missing}, unexpected {extra}")
    if not rows or any(counts[m] != sizes[m] for m in sizes):
        raise ValueError("empty or incomplete declaration inventory")
    if missing := dependencies - names:
        raise ValueError(f"unresolved local references {sorted(missing)}")
    return sorted(rows.values())


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument("--require-target", action="store_true",
                        help="require the reviewed statements and the exact closed string theorem signature")
    parser.add_argument("--require", metavar="NAME", action="append", default=[],
                        help="require this fully qualified public theorem (repeatable)")
    parser.add_argument("--public-theorems", action="store_true",
                        help="emit only public theorems after checking all declarations")
    args = parser.parse_args()
    manifest = sources(ROOT)
    if args.require_target:
        check_statement(ROOT)
    cmd = ["lake", "env", "lean", "-j1", "--run", "scripts/Audit.lean", str(LIB)]
    if args.require_target:
        cmd.append("--require-target")
    result = subprocess.run(cmd, cwd=ROOT, stdout=subprocess.PIPE, encoding="utf-8")
    if result.returncode:
        for line in result.stdout.splitlines():
            if not line.startswith('["'):
                print(line, file=sys.stderr)
        raise ValueError(f"Lean audit exited with status {result.returncode}")
    rows = inventory(result.stdout, manifest)
    public = [r for r in rows if r[3:5] == ("theorem", "public")]
    public_names = {r[2] for r in public}
    if not public:
        raise ValueError("no public theorems")
    if missing := set(args.require) - public_names:
        raise ValueError(f"missing public theorems {sorted(missing)}")
    print(f"Verified {len(manifest)} modules and {len(rows)} declaration records, "
          f"including {len(public_names)} public theorem names in {len(public)} records.",
          file=sys.stderr)
    print("\t".join(COLUMNS))
    for row in public if args.public_theorems else rows:
        print("\t".join(row))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as error:
        sys.exit(f"audit failed: {error}")
