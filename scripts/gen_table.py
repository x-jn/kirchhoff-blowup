#!/usr/bin/env python3
"""Encode a fresh regression/all.sh --output DIR table as Lean integer literals."""

import argparse
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
TARGET = ROOT / "Kirchhoff" / "Certificate" / "TableData.lean"
COUNT = 91
REFERENCE = TARGET.with_name("TableReference.lean")
PRIMARY = TARGET.with_name("TablePrimary.lean")

PROLOGUE = """module

public import Init

@[expose] public section

/-!
# Integer endpoints for the real Taylor calculation

This is the proposed table of enclosures, in units of $2^{-196}$.
The sign changes of the return map have not yet been applied.
The two derivative columns already use the input frame.
The integer comparisons in `TableChecks` concern these numbers. Enclosure of the
flow, its derivative and the arc integrals is a separate mathematical assertion.

Regenerate with `scripts/gen_flights.py`. Nodes 0, 46 and 90 use 256 steps of
degree 42. All remaining nodes use 80 steps with degrees 34 and 19 for the
centre and the full enclosure respectively. The correction has degree 42.
-/

namespace Kirchhoff.Certificate.Table

/-- Closed integer interval, with a common denominator specified separately. -/
structure I where
  lo : Int
  hi : Int
  deriving DecidableEq

/-- The physical centre image, two derivative columns, and four arc integrals. -/
structure Output where
  y : I
  v : I
  yu : I
  vu : I
  ys : I
  vs : I
  Cf : I
  Df : I
  Cg : I
  Dg : I
  deriving DecidableEq

"""


def branch(low, high, indent="  "):
    """Balanced lookup limits the reduction depth for a single entry."""
    if low + 1 == high:
        return f"{indent}row{low:02d}"
    mid = (low + high) // 2
    return (
        f"{indent}if i.val < {mid} then\n"
        f"{branch(low, mid, indent + '  ')}\n"
        f"{indent}else\n"
        f"{branch(mid, high, indent + '  ')}"
    )


FIRST_PROLOGUE = """module

public import Kirchhoff.Certificate.TableData

@[expose] public section

/-!
# Diagnostic reference table

The first integration reports integers in units of $2^{-170}$. Its centre
and derivative include the common sign change. The two derivative columns
are in physical input coordinates. These rows are used only for the
independent overlap and determinant comparisons in `TableDiagnostics`.
-/

namespace Kirchhoff.Certificate.Table.Primary

"""


REFERENCE_PROLOGUE = """module

public import Kirchhoff.Certificate.TableData

@[expose] public section

/-!
# Reference Taylor table

All 91 rows use 256 substeps of order 42 with scale $2^{-196}$. This is
the second integration in the regression comparison. The flight proofs use
a different mesh on part of the table.
-/

namespace Kirchhoff.Certificate.Table.Reference

"""


def render(lines, first=False, reference=False):
    if len(lines) != COUNT:
        raise ValueError(f"expected {COUNT} rows, found {len(lines)}")
    parts = [FIRST_PROLOGUE if first else REFERENCE_PROLOGUE if reference else PROLOGUE]
    for i, line in enumerate(lines):
        row = line.split()
        if len(row) != 20 or not all(re.fullmatch(r"-?[0-9]+", n) for n in row):
            raise ValueError(f"expected 20 signed integers on row {i}")
        entries = []
        for j in range(0, 20, 2):
            lo, hi = int(row[j]), int(row[j + 1])
            if lo > hi:
                raise ValueError(f"reversed interval on row {i}, pair {j // 2}")
            entries.append(f"⟨{lo}, {hi}⟩")
        parts.append(f"def row{i:02d} : Output :=\n  ⟨" + ",\n   ".join(entries) + "⟩\n\n")
    parts.extend([
        "/-- The row associated with each of the 91 nodes. -/\n",
        "def output (i : Fin 91) : Output :=\n",
        branch(0, COUNT),
        "\n\nend Kirchhoff.Certificate.Table" + (".Primary" if first else ".Reference" if reference else "") + "\n",
    ])
    return "".join(parts).encode("utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dump", required=True, type=Path, help="fresh second-dump")
    parser.add_argument("--first", type=Path, help="also process first-dump diagnostics")
    parser.add_argument("--check", action="store_true", help="compare without writing")
    args = parser.parse_args()
    tables = [(REFERENCE, args.dump)]
    if args.first:
        tables.append((PRIMARY, args.first))
    for target, source in tables:
        rows = source.read_text(encoding="ascii").splitlines()
        rendered = render(rows, first=target == PRIMARY, reference=target == REFERENCE)
        if args.check:
            if target.read_bytes() != rendered:
                raise SystemExit(f"{target.name} differs from {source.name}")
            print(f"{target.name} matches 91 rows of 10 intervals")
        else:
            target.write_bytes(rendered)


if __name__ == "__main__":
    main()
