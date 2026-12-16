"""One-sided conditional face-angle supports and the local Delaunay sum."""
from functools import lru_cache
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
SCALE = 2**30
base = json.loads((HERE / 'supports.json').read_text())
table = base['polys'] + json.loads((HERE / 'weak.json').read_text())
exps = [tuple(x) for x in base["exp"]]
zero = (0, 0, 0)


@lru_cache(None)
def validate():
    """Reconstruct signed angular enclosures before accepting any witness."""
    from flint import ctx, arb
    import numpy as np
    import weak_table as w
    import theta_support as ts

    assert exps == ts.exps and len(table) == 6 and len(base["polys"]) == 2
    assert all(len(c) == len(exps) and all(type(v) == int for v in c) for c in table)
    assert SCALE == ts.scale and w.U == ts.U
    ts.verify({'100': table[0], '101': table[1]})
    M = ts.matrix()
    W, err = w.tables()
    assert abs(W).max() < 2**28 and err.max() < 2**26
    assert (2**28 + 2**26) * (SCALE // w.U) * ts.den**3 < 2**63
    for i, c in enumerate(table[2:]):
        assert sum(abs(v) for v in c) * (2*ts.den)**3 < 2**63
        sign = 2*(i % 2) - 1
        limit = (sign*W[i//2] - err).ravel() * (SCALE // w.U) * ts.den**3
        assert np.all(M @ np.array(c, np.int64) <= limit)
    ctx.prec = 120
    assert 3141592653589793 < arb.pi()*10**15 < 3141592653589794


def build(Q, multiply):
    """Expand the appropriate conditional support on the full moment axes."""
    @lru_cache(None)
    def basis(actual, which, target):
        lo, hi = actual
        a, b = target
        e = tuple(int(i == which) for i in range(3))
        # T_1 of the target coordinate as a polynomial of the actual coordinate.
        x = {zero: (lo+hi-a-b)/(b-a), e: (hi-lo)/(b-a)}
        vals = [{zero: Q(1)}, x]
        for j in range(2, 5):
            p = {i: 2*v for i, v in multiply(x, vals[-1]).items()}
            for i, v in vals[-2].items():
                p[i] = p.get(i, 0) - v
            vals.append(p)
        return vals

    @lru_cache(None)
    def get(coords, opposite, weak, sign):
        bit = int(sign > 0)
        if weak is None:
            code = bit
            order = [opposite, (opposite+1) % 3, (opposite+2) % 3]
            boxes = [(Q(475,1000), Q(795,1000))]*3
        else:
            if weak == opposite:
                code = 2 + bit
                order = [weak, (weak+1) % 3, (weak+2) % 3]
            else:
                code = 4 + bit
                order = [weak, opposite, 3-weak-opposite]
            boxes = [(Q(334978,1000000), Q(475,1000))] + [(Q(515,1000), Q(795,1000))]*2
        B = [basis(coords[i], i, box) for i, box in zip(order, boxes, strict=True)]
        out = {}
        for (u, v, w), z in zip(exps, table[code], strict=True):
            q = multiply(multiply(B[0][u], B[1][v]), B[2][w])
            for i, c in q.items():
                out[i] = out.get(i, 0) + c*Q(z, SCALE)
        return out

    return get


def apply(Q, multiply, vertices, allowed, rep, group, move, faces):
    """Return one affine form per signed star and per eligible Delaunay edge."""
    def mult(t):
        return len({move(t, p) for p in group})

    def subtract(row, term, weight):
        for i, c in term.items():
            row[i] = row.get(i, 0) - weight*c

    pol = build(Q, multiply)
    stars = {(i,s): {-1: 2*s*Q(3141592653589793 + int(s > 0), 10**15)}
             for i in vertices for s in (-1, 1)}
    delaunay = {e: {} for e in sorted(allowed)}
    for t, E, coords, parts in faces:
        for j, J in parts:
            for k, v in enumerate(t):
                p = rep((v,))[0]
                opposite = 2 - k  # Edges of (a,b,c) in order ab, ac, bc.
                for sign in (-1, 1):
                    q = pol(coords, opposite, j, sign)
                    row = {}
                    for r, c in q.items():
                        for y, z in J[r].items():
                            row[y] = row.get(y, 0) + c*z
                    subtract(stars[p,sign], row, Q(mult(t), mult((p,))))
                    if j is not None and sign == (1 if j == opposite else -1):
                        e = rep(E[j])
                        subtract(delaunay[e], row, Q(mult(t), mult(e)))
    return list(stars.values()) + list(delaunay.values())


def impose(M):
    """Numerical proposal wrapper. The checker supplies its own face moments."""
    import os
    import cases
    import state as s

    def faces():
        for t, T in M.tri.items():
            if T.face:
                coords = tuple(cases.dom0(e, 0) for e in T.E)
                parts = [(None, T.all)]
                parts += [(j, k) for j, k in enumerate(T.weak) if s.rep(T.E[j]) in M.O]
                yield t, T.E, coords, parts

    forms = apply(s.Q, s.mm, s.vertices, M.O, s.rep, s.group, s.move, faces())
    for i, q in enumerate(forms):
        M.block(1, ('localangle', i))
        M.row(0, 0, q)
    if os.getenv("RIMS") == "1":
        import rim
        rim.impose(M, faces())
