"""First-order enclosure postprocessing. Decimal summaries are for display."""

from dataclasses import dataclass
from fractions import Fraction as Q
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
DEN = 1 << 170
RADIUS = 1496577676626844588240573268701473810
R = Q(RADIUS, DEN)


def require(condition, context):
    if not condition:
        raise ArithmeticError(f"First-order check failed at {context}")


@dataclass(frozen=True)
class I:
    lo: Q
    hi: Q

    def __post_init__(self):
        require(self.lo <= self.hi, "interval order")

    def __add__(self, other):
        if isinstance(other, I):
            return I(self.lo + other.lo, self.hi + other.hi)
        return I(self.lo + other, self.hi + other)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        if isinstance(other, I):
            values = [x*y for x in (self.lo, self.hi) for y in (other.lo, other.hi)]
            return I(min(values), max(values))
        return self * I(other, other)

    __rmul__ = __mul__

    def __abs__(self):
        return max(abs(self.lo), abs(self.hi))

    def recip(self):
        require(self.lo*self.hi > 0, "reciprocal")
        return I(1/self.hi, 1/self.lo)


def product(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def inverse(matrix):
    (a, b), (c, d) = matrix
    scale = 1/(a*d - b*c)
    return [[d*scale, -b*scale], [-c*scale, a*scale]]


def rows(raw, denominator, columns, label):
    table = [[Q(int(t), denominator) for t in line.split()] for line in raw.splitlines()]
    require(len(table) == 91 and all(len(row) == columns for row in table), label)
    return table


def check(points, frames, endpoints):
    require(all(3 < t < 4 and y*y + v*v > Q(1, 100) for y, v, t in points), "node bounds")
    for i, (y, _, _) in enumerate(points):
        require(abs(y)+R < Q(1, 10) if i == 46 else abs(y)-R > Q(1, 10), f"marker {i}")
    require(all(max(abs(row[j])+abs(row[j+1]) for j in (0, 2)) <= 1 for row in frames),
            "frame bounds")
    matrices = [[r[:2], r[2:]] for r in frames]
    edges = 0
    ratios, lip = [Q(0), Q(0)], [Q(0), Q(0)]
    integrals = [[0]*4, [0]*4]
    for i, row in enumerate(endpoints):
        y, v, a, c, b, d, *cd = [I(l, h) for l, h in zip(row[::2], row[1::2])]
        word = int(i > 0)
        integrals[word] = [u+z for u, z in zip(integrals[word], cd)]
        # The first-order integrator has already negated both pairs.
        if i == 90:
            y, v, a, c, b, d = (-x for x in (y, v, a, c, b, d))
        for j in ((0, 1) if i in (0, 90) else (i+1,)):
            target = inverse(matrices[j])
            (aa, bb), (cc, dd) = product(product(target, [[a, b], [c, d]]), matrices[i])
            (e,), (f,) = product(target, [[y-points[j][0]], [v-points[j][1]]])
            # First new coordinate at i, second at j.
            sigma = 1 if aa.lo > 0 else -1
            lower = min(sigma*aa.lo, sigma*aa.hi)
            upper = abs(aa)
            require(lower > 0, f"diagonal {i} -> {j}")
            r0, r1 = (abs(e)/R + 1 + abs(bb))/lower, abs(f)/R + abs(cc) + abs(dd)
            l0, l1 = 1 - (lower-1-abs(bb))/upper, abs(cc) + abs(dd)
            require(max(r0, r1, l0, l1) < Q(231, 250), f"mixed row {i} -> {j}")
            ratios = [max(ratios[0], r0), max(ratios[1], r1)]
            lip = [max(lip[0], l0), max(lip[1], l1)]
            edges += 1

    require(edges == 93, "edge count")
    print(f"{len(endpoints)} rows, {edges} edges")
    print("Largest inclusion tests", list(map(float, ratios)), "contractions", list(map(float, lip)))
    for name, vals, limits in zip("AB", integrals, [(11711, 2115), (11733, 2090)]):
        for mode, (c, d), k in zip("fg", (vals[:2], vals[2:]), limits):
            require(c.hi < 0 and d.lo > 0, f"integral signs {name} {mode}")
            k2 = d * (-c).recip()
            require(Q(k, 10000)**2 < k2.lo <= k2.hi < Q(k+1, 10000)**2, f"K squared {name} {mode}")
            print(name, mode, "C, D, K squared", [(float(i.lo), float(i.hi)) for i in (c, d, k2)])


def main(executable, output):
    nodes = ROOT / "nodes"
    points = rows(nodes.read_bytes(), DEN, 3, "nodes")
    frames = rows((ROOT / "frames").read_bytes(), 10**14, 4, "frames")
    raw = subprocess.check_output([executable, nodes, str(RADIUS)])
    check(points, frames, rows(raw, DEN, 20, "endpoint rows"))
    with Path(output).open("xb") as stream:
        stream.write(raw)
    print("All first-order rational inequalities passed.")


if __name__ == "__main__":
    main(*sys.argv[1:])
