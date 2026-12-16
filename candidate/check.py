"""Exact bridge from a labelled N=22 box to the checked local Gram ball."""
import sys
sys.dont_write_bytecode = True

from fractions import Fraction as Q
from math import comb, isqrt

import config
from compact import check16, unpack

if not __debug__:
    raise RuntimeError("Run without -O")
check16.use_gmpy2()

U = Q("185.287536150")
TARGET = Q(".0749")
CENTER_ERROR = Q(1, 10**9)
SCALE = 10**18


def reference():
    """Enclose all products for rows normalized by their Euclidean norms."""
    lines = (config.case / "reference.txt").read_text().splitlines()
    X = [tuple(map(int, line.split())) for line in lines]
    assert len(X) == 22 and all(len(v) == 3 for v in X)

    def dot(i, j):
        return sum(a * b for a, b in zip(X[i], X[j]))

    box = {}
    energy = Q(0)
    for (i, j), s in zip(config.pairs, config.centers, strict=True):
        d = isqrt(dot(i, i) * dot(j, j))
        assert d > 0
        z = dot(i, j)
        lo, hi = sorted((Q(z, d), Q(z, d + 1)))
        box[i, j] = lo, hi
        assert hi < 1 and max(abs(lo - s), abs(hi - s)) < CENTER_ERROR
        energy += Q(isqrt(int(SCALE**2 / (2 - 2 * hi))) + 1, SCALE)
        if (i, j) in config.edges:
            assert lo > Q(".57735") and hi < config.b
        else:
            assert hi < Q(".29443")
    assert len(box) == comb(22, 2) == 231 and energy < U
    print("Reference energy <", check16.dec_ceil(energy, 16))
    return box


def verify(path, *, inner=False):
    box = reference()
    intervals = config.boxes(inner)
    ct = unpack(path)
    assert ct.sizes == [1] * 22 and ct.edges == config.pairs and len(ct.triples) == 1540
    c, centers = check16.penalty_form(ct)
    c = check16.as_fraction(c)
    assert c == (Q(1, 12500) if inner else Q(1, 4000))
    for e, (lo, hi) in zip(config.pairs, intervals, strict=True):
        row = ct.pair[e]
        assert check16.as_fraction(row["lo"]) <= lo < hi <= check16.as_fraction(row["hi"]), e
        tau = check16.as_fraction(centers[e])
        assert all(abs(q - tau) < CENTER_ERROR for q in box[e])
    print("Checked", len(ct.edges), "intervals, penalty", c, flush=True)
    B = check16.as_fraction(check16.verify(ct)["bound"])
    print("Lower bound", check16.dec_floor(B, 18))
    assert B <= U
    r = Q(isqrt(int(SCALE**2 * (U - B) / c)) + 1, SCALE) + 16 * CENTER_ERROR
    assert 16**2 > comb(22, 2) and r < TARGET
    print("PASS  Gram radius <", check16.dec_ceil(r, 9), "<", TARGET)
    return B, r
