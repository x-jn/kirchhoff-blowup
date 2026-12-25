# Two interval integrations for the Kirchhoff string

Jianuo Xu

Run the following command from the repository root with a C++17 compiler,
the GMP and GMP C++ development libraries, a POSIX shell and Python 3.8
or newer.

```sh
sh regression/all.sh
```

The default is serial. Both integrations build in a fresh temporary directory
and use the same compiler. On macOS the driver looks for Homebrew's GMP and,
when Apple Clang needs it, libomp. This example selects a compiler and
requests three OpenMP threads.

```sh
CXX=clang++ OPENMP=1 OMP_NUM_THREADS=3 sh regression/all.sh
```

Set `GMP_PREFIX` or `OPENMP_PREFIX` to a directory with `include` and `lib`
subdirectories to select a nonstandard installation. Set `CXX` to a single
executable. The driver also accepts `CPPFLAGS`, `CXXFLAGS`, `LDFLAGS`
and `LDLIBS`. OpenMP is optional. When enabled, its default thread count
is four.

Use `sh regression/reproduce.sh` or `sh regression/alt/run.sh` to run one
integration alone. Only the combined command compares the two enclosures.
Pass `--output DIR` to any of the three commands to keep fresh endpoint
tables in a new directory. The parent directory must already exist.
For example, the following command creates both `first-dump` and
`second-dump` inside a temporary folder.

```sh
work=$(mktemp -d)
sh regression/all.sh --output "$work/tables"
wc -l "$work/tables/first-dump" "$work/tables/second-dump"
```

To compare all 96 generated Lean modules with the repository, continue
in the same shell after creating the tables above.

```sh
python3 scripts/gen_nodes.py --check
python3 scripts/gen_table.py --check --first "$work/tables/first-dump" --dump "$work/tables/second-dump"
python3 scripts/gen_flights.py --check --reference "$work/tables/second-dump"
```

The last command compiles the checkpoint generator and reconstructs
all 1,646 checkpoints. With `--check` these commands read the Lean files
without changing them. Omit `--check` to regenerate the files.

## Input and output coordinates

Rows start at zero. The files `nodes` and `frames` provide the same
91 centers and input frames to both integrators. Divide the three entries
of each node by 2^170 to obtain the two section coordinates and trial time.
Divide the four row-major frame entries by 10^14. Each endpoint row contains
ten ordered lower and upper integer pairs.

| Quantity | First integration | Second integration |
| --- | --- | --- |
| Program | `verify.cpp` | `alt/rederive.cpp` |
| Step count | 160 | 256 |
| Taylor degree at center and on box | 69 and 55 | 42 and 42 |
| Denominator | 2^170 | 2^196 |
| First two pairs | Negated terminal section coordinates | Physical terminal section coordinates |
| Next four pairs | Negated derivative in standard coordinates, by columns | Physical derivative applied to the source frame, by columns |
| Last four pairs | C_f, D_f, C_g, D_g from auxiliary columns | C_f, D_f, C_g, D_g from passive columns and integrals |

The two rational postprocessors apply the sign rule, including the extra
flip of the high pair at node 90. Each checks 93 edges, strict mixed-row
bounds below 231/250 and the four open intervals for K from Section 1.
The second checks two pivots on every edge. Printed decimal summaries
play no role in these tests.

The comparison undoes the first sign convention and applies the source
frame before testing all 910 overlaps. At each node the first determinant
interval must contain one and the second must contain the source frame
determinant. The latter test is equivalent to inclusion of one after
dividing by the nonzero frame determinant. The second mixed-row center
test must pass on the five edges 90 to 0, 90 to 1, 0 to 0, 0 to 1 and
45 to 46. Reversing the sign or shifting the receiving center by 100
box radii in the first coordinate must fail on every such edge.

## Reproducibility

The arithmetic in the two C++ integrators follows the fixed input tree.
Changes to those files select optional OpenMP and clarify build details.
Both postprocessors use one canonical copy of the input tables. The
driver checks their SHA-256 digests, then compares the two freshly
generated tables to the original byte digests. Each integration runs
once per combined check. Its own rational postprocessor and the final
comparison use exactly the same output. There is no cache option.

These regressions test finite computations. Both programs use GMP, the
same model and the same input. Acceptance of the runs alone gives no
kernel proof of an enclosure for the differential equation.

## Taylor witnesses

The two integrations above always run at their original orders. A separate
[generator](../scripts/gen_flights.py) uses a compile-time switch in
`alt/rederive.cpp` to propose integer checkpoints. The denominator remains
2^196. Nodes 0, 46 and 90 use 256 steps of degree 42. At the other nodes,
a Euclidean majorant permits 80 steps of length at most 3/64, with degree 34
at the center and 19 on the full box. The short event correction again uses
degree 42. The [proofs](../Kirchhoff/Certificate/Flights.lean) check every
block by kernel reduction. The [diagnostic comparison](../Kirchhoff/Certificate/TableDiagnostics.lean)
also proves that all reference intervals from the second regression fit
inside the corresponding intervals in the mixed table. The implication from
the block tests to actual orbits uses the Taylor bounds and the first-return
argument independently of this diagnostic.
