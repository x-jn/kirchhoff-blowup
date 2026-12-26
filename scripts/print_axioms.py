#!/usr/bin/env python3
"""Cross-check Lean's #print axioms against the full TSV produced by audit.py.

Run after building Kirchhoff. Supply an unfiltered inventory from the same
build. Every public theorem gets a literal command, once per distinct name.
Repeated names in different modules must agree. Raw Lean output, including
diagnostics, can be retained with --output.
"""

import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
HEADER = "source\tmodule\tdeclaration\tkind\tvisibility\tdirect_local\taxioms"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
KINDS = {"definition", "theorem", "opaque", "quotient", "inductive", "constructor", "recursor"}
# Only plain qualified identifiers may be interpolated into Lean source.
IDENTIFIER = re.compile(r"\w[\w'!?]*(?:\.\w[\w'!?]*)*")
AUXILIARY = re.compile(r"(?:^|\.)(?:match|_proof|_sizeOf|_simp|_aux)_[0-9]+(?:\.|$)")
ANSWER = re.compile(
    r"does not depend on any axioms\n|"
    r"depends on axioms: \[([\w.']+(?:,(?: |\n +)[\w.']+)*)\]\n"
)


def names_field(field, line):
    names = json.loads(field)
    if (not isinstance(names, list)
            or not all(isinstance(x, str) and x for x in names)
            or names != sorted(set(names))):
        raise ValueError(f"invalid name list on inventory line {line}")
    return tuple(names)


def read_inventory(path):
    expected = {}
    keys = set()
    declarations = set()
    refs = set()
    public_records = 0
    with path.open(encoding="utf-8") as stream:
        if stream.readline() != HEADER + "\n":
            raise ValueError("expected the full audit.py TSV header")
        for line, raw in enumerate(stream, 2):
            fields = raw.removesuffix("\n").split("\t")
            if len(fields) != 7:
                raise ValueError(f"invalid field count on inventory line {line}")
            source, module, name, kind, visibility, direct, axioms = fields
            if (module.split(".")[0] != "Kirchhoff" or source != module.replace(".", "/") + ".lean"
                    or not name or (module, name) in keys or kind not in KINDS
                    or visibility not in {"private", "internal", "public"}):
                raise ValueError(f"invalid or duplicate declaration on inventory line {line}")
            keys.add((module, name))
            declarations.add(name)
            refs.update(names_field(direct, line))
            deps = names_field(axioms, line)
            if not ALLOWED.issuperset(deps):
                raise ValueError(f"forbidden axioms for {name} on inventory line {line}")
            if (kind, visibility) == ("theorem", "public"):
                if not IDENTIFIER.fullmatch(name):
                    raise ValueError(f"unsupported theorem identifier {name!r}")
                if name in expected and expected[name] != deps:
                    raise ValueError(f"conflicting inventory entries for {name}")
                expected[name] = deps
                public_records += 1
    if not expected or len(keys) == public_records or not refs.issubset(declarations):
        raise ValueError("empty, filtered or incomplete inventory")
    return expected, public_records


def verify_output(raw, expected, source, first_line=2):
    """Consume all diagnostics in command order, allowing wrapped axiom lists."""
    text = raw.replace("\r\n", "\n")
    pos = 0
    warnings = 0
    for line, name in enumerate(sorted(expected), first_line):
        prefix = f"'{name}' "
        if not text.startswith(prefix, pos):
            raise ValueError(f"expected result for {name}, got {text[pos:pos + 180]!r}")
        pos += len(prefix)
        result = ANSWER.match(text, pos)
        if not result:
            raise ValueError(f"malformed result for {name} near {text[pos:pos + 180]!r}")
        pos = result.end()
        actual = tuple(sorted(x.strip() for x in result[1].split(","))) if result[1] else ()
        if not ALLOWED.issuperset(actual) or actual != expected[name]:
            raise ValueError(f"{name} printed {actual}, inventory gives {expected[name]}")
        # Referencing a generated helper can trigger this exact Mathlib warning.
        # Tie it to the identifier and source location of the preceding command.
        if AUXILIARY.search(name):
            warning = (
                f"{source}:{line}:14: warning: `{name}` refers to an auto-generated auxiliary "
                "declaration. These are not stable across refactors; consider using a different "
                "approach.\n\nNote: This linter can be disabled with `set_option linter.auxLemma false`\n"
            )
            if text.startswith(warning, pos):
                pos += len(warning)
                warnings += 1
    if pos != len(text):
        raise ValueError(f"unexpected trailing output {text[pos:pos + 180]!r}")
    return warnings


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inventory", type=Path, required=True, metavar="FILE",
                        help="full TSV from scripts/audit.py")
    parser.add_argument("--output", type=Path, metavar="FILE",
                        help="save the raw Lean output, including diagnostics")
    args = parser.parse_args()
    expected, records = read_inventory(args.inventory)
    if args.output and args.output.exists() and args.inventory.samefile(args.output):
        raise ValueError("output must differ from the inventory")

    with tempfile.TemporaryDirectory(prefix="KirchhoffPrint") as directory:
        source = Path(directory).resolve() / "PrintAxioms.lean"
        with source.open("w", encoding="utf-8") as stream:
            print("import Kirchhoff", file=stream)
            for name in sorted(expected):
                print(f"#print axioms {name}", file=stream)
        cmd = ["lake", "env", "lean", "-j1", "-R", str(source.parent), str(source)]
        result = subprocess.run(cmd, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if args.output:
            args.output.write_bytes(result.stdout)
        raw = result.stdout.decode("utf-8")
        if result.returncode:
            errors = [line for line in raw.splitlines() if "error:" in line]
            print("\n".join(errors[:5]) if errors else raw[-1200:], file=sys.stderr)
            raise ValueError(f"Lean exited with status {result.returncode}")
        warnings = verify_output(raw, expected, source)
    print(f"Verified #print axioms for {len(expected)} public theorem names "
          f"across {records} records. Observed {warnings} auxiliary-name warnings.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as error:
        sys.exit(f"axiom cross-check failed: {error}")
