"""Compare the independent integrations in the same input basis."""

from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sys


ROOT = Path(__file__).resolve().parent
R = F(1496577676626844588240573268701473810, 2**170)
CONTROLS = ((90, 0), (90, 1), (0, 0), (0, 1), (45, 46))


def need(condition, context):
    if not condition:
        raise ArithmeticError(f"Endpoint comparison failed at {context}")


def rows(file, denominator, columns):
    result = [[F(int(s), denominator) for s in line.split()] for line in Path(file).read_bytes().splitlines()]
    need(len(result) == 91 and all(len(row) == columns for row in result), file)
    return result


def intervals(file, denominator):
    result = [list(zip(row[::2], row[1::2])) for row in rows(file, denominator, 20)]
    for i, row in enumerate(result):
        need(all(lo <= hi for lo, hi in row), f"{file} row {i}")
    return result


def times(c, x):
    return tuple(sorted(c*v for v in x))


def multiply(x, y):
    values = [p*q for p, q in product(x, y)]
    return min(values), max(values)


def combine(p, x, q, y):
    a, b = times(p, x)
    c, d = times(q, y)
    return a+c, b+d


def determinant(row):
    return combine(1, multiply(row[2], row[5]), -1, multiply(row[3], row[4]))


def compare(first, second, frames):
    tested = determinants = 0
    for i, (x, y) in enumerate(zip(first, second)):
        a, b, c, d = frames[i]
        # Undo the negation of the first result, then apply the source frame.
        physical = [times(-1, x[0]), times(-1, x[1])]
        for p, q in ((a, c), (b, d)):
            physical.extend(combine(-p, x[k], -q, x[k+2]) for k in (2, 3))
        physical.extend(x[6:])
        for j, ((l, r), (v, w)) in enumerate(zip(physical, y)):
            need(max(l, v) <= min(r, w), f"row {i}, interval {j}")
            tested += 1
        # det(DF) = 1, det(DF B) = det(B). Both signs preserve the determinant.
        lo, hi = determinant(x)
        need(lo <= 1 <= hi, f"first determinant {i}")
        lo, hi = determinant(y)
        need(lo <= a*d-b*c <= hi, f"second determinant {i}")
        determinants += 1

    need(tested == 910 and determinants == 91, "comparison count")
    print("Overlapping intervals in the same basis", tested)
    print("Section determinants enclosing 1 in both routes after frame correction", determinants)


def negative_controls(second, frames, nodes):
    # Check the second row of the mixed update at zero. The unmodified
    # center image itself need not lie in the receiving rectangle.
    count = 0
    for i, j in CONTROLS:
        a, b, c, d = frames[j]
        x, y = second[i][:2]

        def displaced(sign, shift):
            s = combine(sign, x, -1, (nodes[j][0] + shift,)*2)
            t = combine(sign, y, -1, (nodes[j][1],)*2)
            return times(1/(a*d-b*c), combine(-c, s, a, t))

        sign = 1 if i == 90 else -1
        need(max(map(abs, displaced(sign, 0))) < R, f"unmodified edge {i} -> {j}")
        for lo, hi in (displaced(-sign, 0), displaced(sign, 100*R)):
            need(lo > R or hi < -R, f"negative control {i} -> {j}")
            count += 1
    need(count == 10, "negative control count")
    print("Expected failures on sign changes and shifts of receiving centers", count)


def main(first_file, second_file):
    first = intervals(first_file, 2**170)
    second = intervals(second_file, 2**196)
    frames = rows(ROOT / "frames", 10**14, 4)
    nodes = rows(ROOT / "nodes", 2**170, 3)
    compare(first, second, frames)
    negative_controls(second, frames, nodes)


if __name__ == "__main__":
    main(*sys.argv[1:])
