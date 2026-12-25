"""Second-order Taylor balls. Use rational corners for the frame projections."""

from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[1]
DEN = 1 << 170
R = Q(1496577676626844588240573268701473810, DEN)
BOUND = Q(231, 250)


def require(condition, context):
    if not condition:
        raise ValueError(f"Second-order check failed at {context}")


def table(name, columns):
    rows = [[int(t) for t in line.split()] for line in (ROOT / name).read_bytes().splitlines()]
    require(len(rows) == 91 and all(len(row) == columns for row in rows), name)
    return rows


def magnitude(interval):
    return max(abs(t) for t in interval)


def project(frame, xy, base=(0, 0)):
    """Enclose the inverse frame applied to xy minus the receiving center."""
    a, b, c, d = frame
    scale = Q(10**14, a*d - b*c)
    x0, y0 = base
    corners = [
        (scale * (d*(x-x0) - b*(y-y0)), scale * (a*(y-y0) - c*(x-x0)))
        for x, y in product(*xy)
    ]
    return [(min(col), max(col)) for col in zip(*corners)]


def check(nodes, frames, result):
    points = []
    for i, (y, v, t) in enumerate(nodes):
        require(3*DEN < t < 4*DEN and 100*(y*y + v*v) > DEN*DEN, f"node {i}")
        abs_y = abs(Q(y, DEN))
        require(abs_y + R < Q(1, 10) if i == 46 else abs_y - R > Q(1, 10), f"marker {i}")
        a, b, c, d = frames[i]
        require(max(abs(a)+abs(b), abs(c)+abs(d)) <= 10**14 and a*d != b*c, f"frame {i}")
        points.append((Q(y, DEN), Q(v, DEN)))

    lines = result.splitlines()
    require(len(lines) == 91, "row count")
    turns, integrals = [], []
    for i, line in enumerate(lines):
        nums = [Q(int(t), 1 << 196) for t in line.split()]
        require(len(nums) == 20, f"endpoint row {i}")
        intervals = list(zip(nums[::2], nums[1::2]))
        require(all(l <= r for l, r in intervals), f"endpoint order {i}")
        integrals.append(intervals[6:])
        # At the exit of B the higher pair keeps its physical sign.
        raw = [(-r, -l) if i < 90 else (l, r) for l, r in intervals[:6]]
        for j in ((0, 1) if i in (0, 90) else (i+1,)):
            e, f = project(frames[j], raw[:2], points[j])
            a, c = project(frames[j], raw[2:4])
            b, d = project(frames[j], raw[4:6])
            require(a[0]*a[1] > 0, f"diagonal {i} -> {j}")
            least = min(abs(u) for u in a)
            # Test the signed endpoint of greatest magnitude and the midpoint.
            for pivot in (max(a, key=abs), sum(a)/2):
                du = max(abs(1-t/pivot) for t in a) + (1+magnitude(b))/abs(pivot)
                dv = magnitude(c) + magnitude(d)
                iu = du + magnitude(e)/(R*abs(pivot))
                iv = dv + magnitude(f)/R
                ratio = (1 + magnitude(b) + magnitude(e)/R) / least
                require(max(du, dv, iu, iv, ratio) < BOUND, f"mixed row {i} -> {j}")
                turns.append((du, dv, iu, iv))

    require(len(turns) == 2*93, "edge and pivot count")
    print(f"{len(lines)} rows, {len(turns)//2} edges, two pivots per edge")
    print("Largest derivative and inclusion bounds", *[float(max(col)) for col in zip(*turns)])
    for word, arcs, ends in [("A", integrals[:1], (11711, 2115)), ("B", integrals[1:], (11733, 2090))]:
        for j, k in enumerate(ends):
            c, d = [tuple(sum(col) for col in zip(*(p[i] for p in arcs))) for i in (2*j, 2*j+1)]
            label = f"{word} {'fg'[j]}"
            require(c[1] < 0 < d[0], f"integral signs {label}")
            left, right = d[0]/(-c[0]), d[1]/(-c[1])
            require(Q(k, 10000)**2 < left <= right < Q(k+1, 10000)**2, f"K squared {label}")
            print(label, "K squared", float(left), float(right))


def main(executable, output):
    nodes, frames = table("nodes", 3), table("frames", 4)
    data = "".join(" ".join(str(i) for i in n+f) + "\n" for n, f in zip(nodes, frames))
    result = subprocess.check_output([executable], input=data.encode("ascii"))
    check(nodes, frames, result)
    with Path(output).open("xb") as stream:
        stream.write(result)
    print("All second-order rational inequalities passed.")


if __name__ == "__main__":
    main(*sys.argv[1:])
