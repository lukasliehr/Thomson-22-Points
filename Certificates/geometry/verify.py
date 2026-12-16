"""Exact verification of joint weak/strong patches in the 22-point comparison."""
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

if not __debug__:
    raise RuntimeError("Enable assertions")

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'third'))
import verify4 as f
from verify4 import I, P, B1, B2, U1, determinant, face, support
from check import add, addto, constant, exponents, scale, sub, times, Q
c = f.c


def geometry():
    """Scalar tests from next/spectral/README.md, sections 1 and 4."""
    a, b, low, h, rim = c.a, c.b, c.low, c.h, c.rim
    q, v, g = Q(86, 100), Q(274, 1000), Q(43, 100)
    assert low == 2*h*h - 1
    assert (1+a)/2 < q*q
    assert (b-rim)**2 < (2-2*a)*v*v
    assert 1-(1+a)/2-v*v > g*g
    assert 2*q*v**4/(4*(2*h)*(2*g)**2) < Q(1, 256)
    assert rim+b < 1+low and 2*b > 1+a
    for x in (low, a):
        for j, k in ((rim, rim), (rim, b), (b, 1+x-b)):
            assert (j+k)**2/(1+x)+(j-k)**2/(1-x)-1 <= Q(9, 32)+Q(15, 32)*x


def cofactor(G, i, j):
    return scale(determinant(G, i, j), (-1)**(i+j))


class Conditional(f.Four):
    def patch(self, H):
        assert len(H) == len(set(H)) == 4 and all(type(i) is int and i in c.V for i in H)
        assert face(H, (0, 1, 2)) and face(H, (0, 1, 3))
        E = [c.edge(H[i], H[j]) for i, j in P]
        if c.rep(E[0]) not in self.weak:
            return super().patch(H)
        G = [[U1]*4 for _ in I]
        for k, (i, j) in enumerate(P):
            m, r = self.coords[c.rep(E[k])]
            G[i][j] = G[j][i] = add(constant(m, 6), scale(B1[k+1], r))
        D = determinant(G)
        # Discard one variable from each measure using the pointwise rank identity.
        pivot = max((e for e in D if len(support(e)) == 4 and sum(e) == 4),
                    key=lambda e: abs(D[e]))

        def restriction(e, S, weak):
            t = tuple(sorted(H[i] for i in S))
            tr = c.rep(t)
            p = next(g for g in c.group if c.move(t, g) == tr)
            edges, _, X = self.triples[tr]
            old = [c.move(u, p) for u in E]
            exp = tuple(e[old.index(u)] for u in edges)
            if weak:
                j = edges.index(old[0])
                X = self.split[tr][1][j]
            return X[exp]

        full, partial = {}, {}
        for e in exponents(4, 6):
            if e == pivot:
                continue
            S = support(e)
            if not S:
                V = {-1: 1}
            elif len(S) == 2:
                k = P.index(S)
                V = self.pair_moments[c.rep(E[k])][e[k]]
            elif len(S) == 3 and (face(H, S) or sum(e) <= self.opts['join']):
                V = restriction(e, S, False)
            else:
                V = self.new()
            full[e] = V
            if 2 in S and 3 in S:
                partial[e] = self.new()
            else:
                F = (0, 1, 3 if 3 in S else 2)
                partial[e] = restriction(e, F, True)
        for X in (full, partial):
            X[pivot] = add(*(scale(X[e], -q/D[pivot]) for e, q in D.items() if e != pivot))
        for weak, X in ((True, partial), (False, {e: sub(q, partial[e]) for e, q in full.items()})):
            self.condition(G, E, weak, X)

    def condition(self, G, E, weak, X):
        def take(poly):
            r = {}
            for e, v in poly.items():
                addto(r, X[e], v)
            return r

        def gram(basis, weight):
            self.block(len(basis), lambda i, j: take(times(times(basis[i], basis[j]), weight)))

        def scalar(p):
            self.scalar(take(p))

        gram(B2, U1)
        intervals = [self.interval(c.rep(e)) for e in E]
        intervals[0] = (c.low, c.a) if weak else (c.a, c.b)
        if weak:
            intervals[1:5] = [(c.rim, c.b)] * 4
        normals = []
        for (i, j), (lo, hi) in zip(P, intervals, strict=True):
            z = scale(sub(G[i][j], constant((lo+hi)/2, 6)), 2/(hi-lo))
            normals.append(z)
            gram([U1]+B1[:0:-1], sub(U1, times(z, z)))
        scalar(sub(cofactor(G, 2, 3), constant(Q(47, 1000), 6)))
        endpoints = [add(U1, scale(z, s)) for z in normals for s in (-1, 1)]
        if weak:
            for i in I:
                row_sum = add(*(cofactor(G, i, j) for j in I))
                support_sign = 1 if i >= 2 else -1
                for weight in endpoints:
                    scalar(times(weight, scale(row_sum, support_sign)))
            rim_sum = add(*(G[i][j] for i, j in P[1:5]))
            gram([U1]+B1[:0:-1], sub(add(constant(Q(513, 256), 6), scale(G[0][1], 2)), rim_sum))
            gram([U1]+B1[:0:-1], sub(add(constant(Q(9, 32), 6), scale(G[0][1], Q(15, 32))), G[2][3]))

        K = [[sub(times(G[i][k], G[j][l]), times(G[i][l], G[j][k]))
              for k, l in P] for i, j in P]

        def lifted(A, weight):
            def entry(i, j):
                a, p = divmod(i, 7)
                b, q = divmod(j, 7)
                return take(times(times(A[a][b], weight), times(B1[p], B1[q])))
            self.block(7*len(A), entry)

        lifted(K, U1)
        for weight in endpoints:
            lifted(G, weight)


def _evaluate(path, row, floor):
    path = Path(path)
    if path.suffix == '.qx':
        from transport import unpack
        assert path.stem == str(row)
        with TemporaryDirectory() as work:
            dest = Path(work)
            unpack((path, dest))
            return _evaluate(dest / f'{row}.xz', row, floor)
    c.check_graph(row)
    c.Checker.root_data.cache_clear()
    f.lowdet()
    geometry()
    f.cut()
    obj = Conditional(path, row, False)
    if not floor:
        return obj.check()
    # As in third/low.py, undo the charge for requiring an insertion.
    # Do not use any stabilizer identifications to improve this lower bound.
    obj.initialize()
    obj.counts_and_slopes()
    obj.legendre()
    obj.roots()
    obj.intervals()
    assert next(obj.factors, None) is None
    assert all(type(v) in (int, Q) for v in obj.residual.values())
    assert obj.empty_charge >= 0
    loss = sum(abs(v) for i, v in obj.residual.items() if i != -1)
    return Q(obj.residual[-1] - loss - obj.empty_charge) / obj.unit


def verify(path, row):
    """Require a strict exclusion."""
    return _evaluate(path, row, False)


def lower(path, row):
    """Return a certified floor, with no exclusion test."""
    return _evaluate(path, row, True)


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--floor', action='store_true')
    parser.add_argument('paths', nargs='+', type=Path)
    args = parser.parse_args()
    for path in args.paths:
        row = int(path.stem)
        if args.floor:
            B = lower(path, row)
            print('row', row, 'lower bound rounded down at scale 10^16', B*10**16//1)
        else:
            verify(path, row)
