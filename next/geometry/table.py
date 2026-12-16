"""Bernstein and midpoint subdivision, from sieve/table.py."""
import math
from fractions import Fraction as Q
def bernstein(p, a, b, n):
    # Change variable r=a+(b-a)*s and elevate all terms to degree n.
    x = [
        sum(p[j] * math.comb(j, i) * a ** (j - i) for j in range(i, len(p))) * (b - a) ** i / math.comb(n, i)
        for i in range(len(p))
    ]
    return [sum(x[k] * math.comb(i, k) for k in range(min(i + 1, len(x)))) for i in range(n + 1)]


def parts(coeffs, depth):
    if not depth:
        yield coeffs
        return
    left = [coeffs[0]]
    right = [coeffs[-1]]
    v = coeffs
    while len(v) > 1:
        v = [(a + b) / 2 for a, b in zip(v, v[1:])]
        left.append(v[0])
        right.append(v[-1])
    yield from parts(left, depth - 1)
    yield from parts(right[::-1], depth - 1)


