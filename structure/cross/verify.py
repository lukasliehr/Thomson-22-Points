"""Verify a crossing witness using rational arithmetic and integer subdivision."""
import json
import math
import sys
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run Python without -O")

import general as ck
from general import Q, test_box


def display(v):
    """For logging only."""
    return int(v.numerator) / int(v.denominator)


def check(path, executable):
    data = json.loads(Path(path).read_text())
    n, *args = data["geometry"]
    a, b, t, c, lam, side_lo, diag_hi = [Q(x, 10000) for x in args]
    assert n == 22 and b == Q(159,200)
    if Path(path).name == "cross22.json":
        assert a == Q(19,40)
        degree, claim = 24, Q(185292986903,10**9)
    else:
        assert Path(path).name == "cross22_470.json" and a == Q(47,100)
        degree, claim = 28, Q(185288089677,10**9)
    target = Q(18528753615, 10**8)
    p, h, m = (1 + a) / 2, t*t, n - 4
    print("Checking N", n, "target", target, "threshold", a, "upper", b, flush=True)
    # Convex combination weights and the lower bound on 4 y.z
    assert p <= b and 0 < t < 1 and c > 0
    assert p*(p+(1-p)*t)**2 > b*b*(p+(1-p)*h)
    assert (1-p)**2 - 2*c*p < 0
    assert p*(1-p) - 2*c*p + ((1-p)**2 - 2*c*p)*h/2 - c*c*2*h*(1+h/2)**2 > 0
    assert 0 < lam <= (1-h)*p/b

    # Guaranteed side and diagonal intervals, then emptiness of contact triangles
    assert 2*c > b-p and (b-side_lo)/4 <= 2*c
    assert -1 <= side_lo <= b-8*c*(b-p)/(2*c-(b-p))
    assert 2*b*b/p-1 <= diag_hi <= b
    assert (1+2*a)/3 > b*b and (1+a)/2 > b*b

    ck.BOX = {"S": (side_lo, b), "D": (a, diag_hi), "X": (Q(-1), b), "Y": (Q(-1), b)}
    ck.PAIRS = {"S": 4, "D": 2, "X": 4*m, "Y": math.comb(m, 2)}
    ck.COUNTS = {"SSD": 4, "SXX": 4*m, "DXX": 2*m,
                 "XXY": 4*math.comb(m, 2), "YYY": math.comb(m, 3)}
    ck.POINT_COUNT = n
    ck.MARKED_ORDER = data["M"]
    assert 1 <= ck.MARKED_ORDER <= 12

    obj = ck.Four(path, p, a, c, lam)
    bound = sum(ck.COUNTS[t]*v for t, v in obj.C.items())
    bound -= sum(4*z[0][0] + m*z[1][1] for z in obj.Z)
    print("Raw", display(bound), flush=True)
    for t, count in ck.COUNTS.items():
        cost, nodes = test_box(t, *obj.polynomial(t), executable, degree)
        bound -= count*cost
        print(t, "nodes", nodes, "loss", display(count*cost), flush=True)
    print("Bound", display(bound), "margin", display(bound-target), flush=True)
    assert bound > claim > target
    print("PASS crossing excluded, margin in units of 1e-9 >=", int((bound-target)*10**9))


if __name__ == "__main__":
    check(sys.argv[1], Path(sys.argv[2]).resolve())
