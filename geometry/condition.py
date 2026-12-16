"""Numerical proposal for joint two-face tests. Acceptance only uses verify.py.

The conditional face lookup follows research/proposals/split4.py. Here the
two states also get endpoint-weighted vector Grams. The inserted state
gets oriented supporting-plane tests and two lifted diagonal bounds.
"""
from full import *


def face_table(B, H):
    """Reuse all weak moments supported on one or both of the incident faces."""
    J = {}
    for exp in exps(4, 6):
        _, S, _ = key6(exp)
        if 2 in S and 3 in S:
            continue
        L = (0, 1, 3 if 3 in S else 2)
        t = tuple(sorted(H[i] for i in L))
        r = rep(t)
        T = B.tri[r]
        g = next(p for p in group if move(t, p) == r)
        j = T.E.index(edge(g[H[0]], g[H[1]]))
        z = [0]*3
        for i, k in choose(L, 2):
            z[T.E.index(edge(g[H[i]], g[H[k]]))] = exp[E6.index((i, k))]
        J[exp] = T.weak[j][tuple(z)]
        B.hh.update(J[exp])
    return J


class Split(Full):
    def hinge(self, H):
        _, E = six(self, H)
        if (rep(E[0]) not in self.O or not isface(H, (0, 1, 2))
                or not isface(H, (0, 1, 3))):
            return super().hinge(H)
        J = face_table(self, H)
        order = int(os.getenv("JOIN", "2"))
        link = {}
        U = [[const(k=6)]*4 for _ in range(4)]
        for t, (i, j) in enumerate(E6):
            U[i][j] = U[j][i] = normed(E[t], 0, t, 6)
        D = minor(U)
        pivot = max((e for e in D if key6(e)[0] == 4 and sum(e) == 4),
                    key=lambda e: abs(D[e]))
        for e in exps(4, 6):
            if e == pivot:
                continue
            n, S, x = key6(e)
            if not n:
                v = unit()
            elif n == 2:
                v = self.pair(edge(H[S[0]], H[S[1]]), 0, x[0])
            elif n == 3 and (isface(H, S) or sum(x) <= order):
                vertex = tuple(sorted(H[i] for i in S))
                r = rep(vertex)
                T = self.tri[r]
                g = next(p for p in group if move(vertex, p) == r)
                z = [0]*3
                for (i, j), k in zip(choose(S, 2), x):
                    z[T.E.index(edge(g[H[i]], g[H[j]]))] = k
                v = T.link[(0, 0, 0), tuple(z)]
                self.hh.update(v)
            else:
                v = unit(self.new())
            link[e] = v
            if e not in J:
                J[e] = unit(self.new())
        s = D.pop(pivot)
        for X in (J, link):
            z = {}
            for e, c in D.items():
                addto(z, X[e], -c/s)
            X[pivot] = z
        self.conditional(H, E, U, J, True)
        self.conditional(H, E, U, {e: sub(v, J[e]) for e, v in link.items()}, False)

    def conditional(self, H, E, U, X, weak):
        def value(poly):
            r = {}
            for e, c in poly.items():
                addto(r, X[e], c)
            return r

        def gram(name, d, p):
            self.block(len(exps(d, 6)), ('quad', H, name), ('hinge', H))
            for i, j, expr in weight(d, 6, p):
                self.row(i, j, value(expr))

        one = const(k=6)
        gram('unit', 2, one)
        endpoints = []
        for k, (i, j) in enumerate(E6):
            lo, hi = dom0(E[k], 0)
            if k == 0:
                lo, hi = (l, a) if weak else (a, b)
            elif weak and k < 5:
                lo = rim
            T = U[i][j]
            gram(('int', k), 1, scale(mm(sub(T, const(lo, k=6)), sub(const(hi, k=6), T)),
                                        4/(hi-lo)**2))
            z = scale(sub(T, const((lo+hi)/2, k=6)), 2/(hi-lo))
            for s in (-1, 1):
                endpoints.append((k, s, many(one, scale(z, s))))
        gram('sign', 0, sub(minor(U, (2,), (3,)), const(.047, k=6)))
        if weak:
            for i in range(4):
                t = many(*(minor(U, (i,), (j,)) for j in range(4)))
                t = scale(t, 1 if i >= 2 else -1)
                for k, s, z in endpoints:
                    gram(('support', i, k, s), 0, mm(t, z))
            rim_sum = many(*(U[i][j] for i, j in E6[1:5]))
            gram(('delaunay', 0), 1, many(const(513/256, k=6), scale(U[0][1], 2),
                                           scale(rim_sum, -1)))
            gram(('delaunay', 1), 1, many(const(9/32, k=6), scale(U[0][1], 15/32),
                                           scale(U[2][3], -1)))

        basis = [one]+[axis(i, k=6) for i in range(6)]
        cross = [(e, p) for e in E6 for p in basis]
        self.block(42, ('quad', H, 'spin2'), ('hinge', H))
        for i, ((u, v), p) in enumerate(cross):
            for j, ((w, z), q) in enumerate(cross[:i+1]):
                K = sub(mm(U[u][w], U[v][z]), mm(U[u][z], U[v][w]))
                self.row(i, j, value(mm(K, mm(p, q))))
        vectors = [(i, p) for i in range(4) for p in basis]
        for k, s, z in endpoints:
            self.block(28, ('quad', H, 'vectors', k, s), ('hinge', H))
            for i, (g, p) in enumerate(vectors):
                for j, (h0, q) in enumerate(vectors[:i+1]):
                    self.row(i, j, value(mm(mm(z, U[g][h0]), mm(p, q))))
