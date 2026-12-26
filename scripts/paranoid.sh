#!/bin/sh
# Run from a reviewed checkout after building the locked dependencies.
# Each attempt gets a private log. Exit 77 means the toolchain lacks this check.
set -eu
[ "$#" -le 1 ] || { echo 'Usage: sh scripts/paranoid.sh [log-directory]' >&2; exit 64; }
cd "$(dirname "$0")/.."
base=${1:-.build/paranoid}
mkdir -p "$base"
log=$(mktemp -d "$base/run.XXXXXXXX")
printf 'Lake diagnostics in %s\n' "$log"

finish() {
    printf '%s\n' "$2" > "$log/status"
    cat "$log/status"
    exit "$1"
}

run_lake() {
    phase=$1
    shift
    rc=0
    lake check "$@" > "$log/$phase.log" 2>&1 || rc=$?
    printf '%s\n' "$rc" > "$log/$phase.exit"
    printf 'lake check %s (exit %s)\n' "$*" "$rc"
    cat "$log/$phase.log"
}

supports() {
    grep -Eq "^[[:space:]]*$1([[:space:]]|$)" "$log/help.log"
}

# Require a standalone sandbox diagnostic. The first message is from
# Check.mkContext in Lake 4.37.1.
sandbox_startup_failure() {
    case "$(cat "$log/first.log")" in
        'error: `lake check` sandboxes the code it checks with `bwrap`, which needs Linux namespaces.'|\
        'sandbox-exec: sandbox_apply: Operation not permitted'|\
        'sandbox-exec: sandbox_init: Operation not permitted'|\
        'error: sandbox-exec failed to initialize: Operation not permitted'|\
        'error: failed to initialize sandbox-exec: Operation not permitted') return 0 ;;
        *) return 1 ;;
    esac
}

# Pin the reviewed build configuration, verify all Git revisions and require
# unchanged build inputs. These consistency checks presuppose a trusted source
# for the checkout.
reviewed_inputs() {
    python3 -I - <<'PY'
import hashlib
import json
from pathlib import Path
import subprocess

pins = {
    "lean-toolchain": "8fb7c58358b1b6d48fcc33c9b1346e0b3e1e0fca517e1e3c0f8d36860b75c205",
    "lakefile.toml": "a393d85b056b9c78da5cf72a49d0549a7ea686f91f0e7e4da145e4721009693f",
    "lake-manifest.json": "4a48d5ef0ee1e7028b23bcea3f35a64e3058756651a6d25c37ad63fbbd91b1bd",
}

def require(ok, message):
    if not ok:
        raise SystemExit(message)

def checkout(path, revision=None):
    def git(*args):
        return subprocess.check_output(["git", "--no-optional-locks", "-C", str(path), *args],
                                       text=True).strip()

    require(path.is_dir() and path.absolute() == path.resolve(), f"Missing or linked {path}")
    require(git("rev-parse", "--show-toplevel") == str(path.resolve()), f"Wrong root {path}")
    head = git("rev-parse", "--verify", "HEAD")
    require(revision is None or head == revision, f"Unexpected revision for {path}")
    scope = [] if revision else ["--", "*.lean", *pins, "scripts/paranoid.sh"]
    require(not git("status", "--porcelain=v1", "--untracked-files=all", *scope),
            f"Modified build inputs in {path}")
    print(path, head)

for filename, digest in pins.items():
    p = Path(filename)
    require(p.is_file() and not p.is_symlink() and hashlib.sha256(p.read_bytes()).hexdigest() == digest,
            f"Unreviewed or absent {filename}")

require(not Path("lakefile.lean").exists(), "Unexpected alternative Lake configuration")
require(Path("Kirchhoff.lean").is_file() and Path("Kirchhoff").is_dir(), "Missing default target")
checkout(Path("."))
manifest = json.loads(Path("lake-manifest.json").read_bytes())
for dep in manifest["packages"]:
    checkout(Path(manifest["packagesDir"]) / dep["name"], dep["rev"])
PY
}

run_lake help --help
if [ "$rc" -ne 0 ]; then
    if grep -Eiq '(unknown|unrecognized|invalid) (command|subcommand).*check' "$log/help.log"; then
        finish 77 'paranoid 未执行（Lake 不支持 check）'
    fi
    finish "$rc" 'Unable to inspect lake check --help'
fi
supports --paranoid || finish 77 'paranoid 未执行（Lake 不支持 --paranoid）'

run_lake first --paranoid
[ "$rc" -ne 0 ] || finish 0 'paranoid 通过（已启用 Lake 沙盒）'
if [ "$(uname -s)" != Darwin ] || ! supports --inadvisably-no-sandbox || ! sandbox_startup_failure; then
    finish "$rc" 'Lake check failed. No retry.'
fi
if ! reviewed_inputs > "$log/inputs.log" 2>&1; then
    cat "$log/inputs.log" >&2
    finish "$rc" 'Could not verify the reviewed inputs. No retry.'
fi
run_lake retry --paranoid --inadvisably-no-sandbox
[ "$rc" -eq 0 ] || finish "$rc" 'Lake check failed on the single unsandboxed retry.'
finish 0 'paranoid 通过（未启用 Lake 沙盒）'
