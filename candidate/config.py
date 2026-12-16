"""Pair domains obtained from the labelled graph. All endpoints are rational."""
import itertools
import json
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path

case = Path(__file__).resolve().parents[1] / "local"
meta = json.loads((case / "graph.json").read_text())
pairs = list(itertools.combinations(range(22), 2))
products = {tuple(e): Q(o["t"]) for o in meta["pair_orbits"] for e in o["entries"]}
centers = [Q(round(products[e] * 10**10), 10**10) for e in pairs]
A = meta["adjacency"]
edges = {e for e in pairs if A[e[0]][e[1]]}
a, b = Q(".475"), Q(".795")


def boxes(inner):
    """The optional inner box has no common-count upper bound."""
    assert len(A) == 22 and all(len(row) == 22 for row in A)
    assert all(A[i][i] == 0 for i in range(22))
    assert all(A[i][j] == A[j][i] in (0, 1) for i, j in pairs)
    counts = Counter()
    bounds = []
    for (i, j), s in zip(pairs, centers, strict=True):
        if (i, j) in edges:
            lo, hi = a, b
        else:
            c = sum(A[i][k] * A[j][k] for k in range(22))
            counts[c] += 1
            lo = 2 * c * a**2 / (1 + (c - 1) * b) - 1 if c else Q(-1)
            hi = Q(".115") if c == 0 and not inner else a
        if inner:
            lo = max(lo, s - Q(".35"))
            hi = min(hi, s + Q(".35"))
        bounds.append((lo, hi))
    assert len(edges) == 60 and counts == {0: 81, 1: 30, 2: 60}
    return bounds
