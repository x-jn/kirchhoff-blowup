"""Reconstruct exact checkpoints and generate kernel proofs of all flights."""

import argparse
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
CERT = ROOT / "Kirchhoff" / "Certificate"
sys.dont_write_bytecode = True
sys.path.insert(0, str(ROOT / "regression"))
from run import compiler, check_bytes


sys.path.insert(0, str(ROOT / "scripts"))
from gen_table import render

PILOTS = (0, 46, 90)


def calculate():
    reg = ROOT / "regression"
    rows = []
    for name in ("nodes", "frames"):
        check_bytes(reg / name)
        rows.append((reg / name).read_text().splitlines())
        if len(rows[-1]) != 91:
            raise ValueError(f"{name} must contain 91 rows")
    data = [f"{node} {frame}\n" for node, frame in zip(*rows)]
    with TemporaryDirectory() as tmp:
        exe = Path(tmp) / "checkpoints"
        opts, libs = compiler()

        def run(source, grid, selected):
            flags = ["-DKIRCHHOFF_LONG_FLIGHT"] if grid == 80 else []
            subprocess.run([*opts, *flags, str(ROOT / source), "-o", str(exe), *libs], check=True)
            return subprocess.run([str(exe)], input="".join(data[i] for i in selected),
                                  text=True, stdout=subprocess.PIPE, check=True).stdout

        return (run("scripts/checkpoints.cpp", 256, PILOTS),
                run("scripts/checkpoints.cpp", 80, range(91)),
                run("regression/alt/rederive.cpp", 80, range(91)))


def read_state(lines, mode, step):
    row = list(map(int, next(lines).split()))
    if row[:2] != [mode, step] or len(row) != (38 if mode else 10):
        raise ValueError(f"Malformed checkpoint, expected {mode} {step}")
    if any(r < 0 for r in row[3::2]):
        raise ValueError("Negative radius")
    return ",\n    ".join(f"⟨{m}, {r}⟩" for m, r in zip(row[2::2], row[3::2]))


def node(i, lines, grid):
    proof_api = "Timeline" if grid == 256 else "LongTimeline"
    name = f"Kirchhoff.Certificate.Flights.N{i:02}"
    out = [f"""module

public import Kirchhoff.Certificate.{proof_api}

@[expose] public section

/- Flight {i}, {grid} substeps. Integer proposals are checked in the kernel at every block boundary. -/

namespace {name}

open Taylor
set_option maxHeartbeats 400000
set_option maxRecDepth 9000
set_option Elab.async false
"""]
    for mode, full, prefix, size in [(0, "false", "p", 16), (1, "true", "q", 8)]:
        prev = f"(Section.initial {i} {full})"
        proof = f"({proof_api}.zero {i} {full})"
        if grid == 256:
            validate, params = "Blocks.validBlock", f"(Section.dt {i}) {full} {size}"
        else:
            validate = "LongStep.validBlock KernelTaylor.polynomial"
            params = f"(LongStep.dt80 {i}) {full} {19 if mode else 34} {size}"
        for k in [*range(size, grid + 1, size), grid + 1]:
            state = read_state(lines, mode, k)
            key = f"{prefix}{k:03}"
            out.append(f"""private def {key} : State B :=
  Blocks.read [
    {state}]
""")
            if k == grid + 1:
                out.append(f"""private theorem {prefix}_event : Timeline.AtReturn {i} {full} {key} :=
  {proof_api}.correction {proof} (by decide +kernel) (by decide +kernel)
""")
            else:
                out.append(f"""private theorem {key}_ok :
    {validate} {prev} {key} {params} = true := by
  decide +kernel

private theorem {key}_at : {proof_api}.AtStep {i} {full} {k} {key} :=
  {proof_api}.block {proof} {key}_ok
""")
                prev = key
                proof = f"{key}_at"
    out.append(f"""theorem row{i:02} : Timeline.Encloses {i} :=
  Timeline.finish p_event q_event (by decide +kernel) (by decide +kernel)

end {name}
""")
    return "\n".join(out)


def index():
    imports = "\n".join(f"public import Kirchhoff.Certificate.Flights.Node{i:02}" for i in range(91))
    proofs = "\n".join(f"  · exact N{i:02}.row{i:02}" for i in range(91))
    return f"""module

{imports}

@[expose] public section

namespace Kirchhoff.Certificate.Flights

theorem all (i : Fin 91) : Timeline.Encloses i := by
  fin_cases i
{proofs}

end Kirchhoff.Certificate.Flights
"""


def generate(reference, exact, long, expanded):
    short_grid = iter(exact.splitlines())
    long_grid = iter(long.splitlines())
    targets = expanded.splitlines()
    if len(targets) != 91 or len(reference) != 91:
        raise ValueError("Missing endpoint rows")
    files = {}
    for i in range(91):
        proposal = node(i, long_grid, 80)
        if i in PILOTS:
            proposal = node(i, short_grid, 256)
            targets[i] = reference[i]
        files[CERT / "Flights" / f"Node{i:02}.lean"] = proposal.encode()
    for lines in (short_grid, long_grid):
        if next(lines, None) is not None:
            raise ValueError("Unexpected extra checkpoints")
    files[CERT / "Flights.lean"] = index().encode()
    files[CERT / "TableData.lean"] = render(targets)
    return files


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--reference", type=Path, required=True, help="fresh second-dump")
    args = parser.parse_args()
    check_bytes(args.reference)
    files = generate(args.reference.read_text().splitlines(), *calculate())
    if not args.check:
        (CERT / "Flights").mkdir(exist_ok=True)
    for path, content in files.items():
        if args.check:
            if path.read_bytes() != content:
                raise ValueError(f"Stale generated module {path.name}")
        else:
            path.write_bytes(content)
    if set((CERT / "Flights").glob("*.lean")) != {p for p in files if p.parent != CERT}:
        raise ValueError("Unexpected flight files")
    print("91 flights, 1646 integer checkpoints")


if __name__ == "__main__":
    main()
