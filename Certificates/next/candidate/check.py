"""Independent exact checker for the orbit cover of a weakly completed reference mesh."""
from collections import Counter
from functools import lru_cache, reduce
from itertools import combinations as choose, product
from math import comb, isqrt
from operator import mul
from pathlib import Path
import json
import lzma
from gmpy2 import mpq as Q

if not __debug__:
    raise RuntimeError("Enable assertions")

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
graph = json.loads((ROOT / "local/graph.json").read_text())
A = graph["adjacency"]
group = [tuple(p) for p in graph["automorphisms"]]
V = range(22)
pairs = list(choose(V, 2))
order = [(0, 5), (1, 14), (0, 2), (1, 20)]
edges = {e for e in pairs if A[e[0]][e[1]]}
C = {e: [k for k in V if A[e[0]][k] and A[e[1]][k]] for e in pairs}
a, b, low, rim, h = (Q(v, 10**6) for v in (475000, 795000, 334978, 515000, 817000))
upper = Q(18528753615, 10**8)


def edge(i, j):
    return min(i, j), max(i, j)


def move(t, p):
    return tuple(sorted(p[i] for i in t))


@lru_cache(None)
def rep(t):
    return min(move(t, p) for p in group)


multiplicity = Counter(rep(e) for e in pairs)
orbits = sorted(multiplicity)
triangles = sorted({rep(t) for t in choose(V, 3)})
vertices = sorted({min(p[i] for p in group) for i in V})


def check_graph():
    assert len(A) == 22 and all(len(row) == 22 for row in A)
    assert all(A[i][i] == 0 for i in V)
    assert all(A[i][j] == A[j][i] in (0, 1) for i, j in pairs)
    assert set(map(sum, A)) == {5, 6} and len(edges) == 60
    assert len(set(group)) == len(group) == 24
    for p in group:
        assert sorted(p) == list(V) and {move(e, p) for e in edges} == edges
        assert all(tuple(p[i] for i in g) in group for g in group)
    assert all(len(C[e]) == 2 for e in edges)
    for e in set(pairs) - edges:
        assert len(C[e]) <= 2
        if len(C[e]) == 2:
            i, j = C[e]
            assert A[i][j]
    assert set(order) == {rep(e) for e in edges}
    assert [multiplicity[e] for e in order] == [12, 12, 24, 12]
    cover = json.loads((ROOT / "families/four.json").read_text())["cells"]
    assert [tuple(c["weak"]) for c in cover] == order
    for row, e in zip(cover, order, strict=True):
        assert {tuple(t) for t in row["minimal_in"]} == {move(e, p) for p in group}


# Dictionaries represent either affine expressions in moments (constant key -1)
# or polynomials in a tensor Chebyshev basis (tuple of nonnegative indices).
def addto(d, src, c=1):
    for i, v in src.items():
        d[i] = d.get(i, 0) + c * v


def add(*args):
    out = {}
    for arg in args:
        addto(out, arg)
    return {i: v for i, v in out.items() if v}


def scale(p, c):
    return {i: v * c for i, v in p.items() if v * c}


def sub(p, q):
    return add(p, scale(q, -1))


def constant(c=1, n=3):
    return {(0,) * n: c}


def axis(i, d=1, n=3):
    return {tuple(d if j == i else 0 for j in range(n)): 1}


@lru_cache(None)
def product_indices(i, j):
    return tuple(product(*[(abs(x-y), x+y) if x*y else (x+y,) for x, y in zip(i,j)]))


def times(p, q):
    out = {}
    for i, x in p.items():
        for j, y in q.items():
            terms = product_indices(i, j)
            c = x * y * Q(1, len(terms))
            for z in terms:
                out[z] = out.get(z, 0) + c
    return {i: v for i, v in out.items() if v}


def square(p):
    return times(p, p)


def determinant(U):
    return sub(add(constant(), scale(reduce(times, U), 2)), add(*map(square, U)))


@lru_cache(None)
def exponents(d, n=3):
    return tuple(sorted((e for e in product(range(d+1), repeat=n) if sum(e) <= d),
                        key=lambda e: (sum(e), e)))


@lru_cache(None)
def minorant(lo, hi):
    # Odd truncation in powers of the normalized product. Every discarded
    # Chebyshev coefficient is nonnegative, so pay its magnitude once.
    val = 1 / (2 - lo - hi)
    c = Q(isqrt(int(val * 10**38)), 10**19)
    ratio = (hi - lo) / (2 - lo - hi)
    assert 0 < ratio < 1 and c*c <= val
    coeff = [Q(0)] * 20
    for n in range(100):
        for j in range(n % 2, n+1, 2):
            v = c * comb(n, (n-j)//2) * Q(1 if j == 0 else 2, 2**n)
            if j < 20:
                coeff[j] += v
            else:
                coeff[0] -= v
        c *= ratio * Q(2*n+1, 2*n+2)
    return coeff


def cheb(t, d):
    p = [constant(n=1), t]
    for _ in range(1, d):
        p.append(sub(scale(times(t, p[-1]), 2), p[-2]))
    return p


class Checker:
    def __init__(self, path, number):
        with lzma.open(path, 'rt') as f:
            w = json.load(f)
        assert w["case"] == number and number in range(1, 5)
        self.D, bits = w["D"], w["bits"]
        assert self.D in (4, 6, 8, 10, 12) and type(bits) is int and 0 <= bits <= 54
        self.d = self.D // 2
        self.factors = iter(w["factors"])
        self.angles = w.get("angles")
        self.blocks = 0
        self.unit = 2 ** (2*bits)
        self.residual = Counter()
        self.n = 0
        self.mark = order[number-1]
        self.allowed = set(order[number-1:])
        self.pair_moments = {}
        self.coords = {}
        self.triples = {}
        self.weak = {}
        self.split = {}

    def new(self):
        self.n += 1
        return {self.n: 1}

    def fresh_pair(self, e):
        lo, hi = self.interval(e)
        assert lo < hi < 1
        self.coords[e] = ((lo + hi) / 2, (hi - lo) / 2)
        self.pair_moments[e] = [{-1: 1}] + [self.new() for _ in range(19)]
        for p, cf in zip(self.pair_moments[e], minorant(lo, hi), strict=True):
            addto(self.residual, p, cf * multiplicity[e] * self.unit)

    def interval(self, e):
        if e in edges:
            return (low if e in self.allowed else a), b
        if not C[e]:
            return Q(-1), Q(115, 1000)
        if len(C[e]) == 1:
            z = 2 * low if sum(A[C[e][0]]) == 6 else low + a
            lo, hi = z*z/2 - 1, Q(435, 1000)
        else:
            lo, hi = (low + rim)**2 / (1 + b) - 1, a
        paths = sorted([sum(low if rep(edge(i,j)) in self.allowed else a for i in e)
                        for j in C[e]], reverse=True)
        for k in range(1, len(paths)+1):
            lo = max(lo, sum(paths[:k])**2 / (2*k*(1+(k-1)*b)) - 1)
        return lo, hi

    def initialize(self):
        for e in orbits:
            self.fresh_pair(e)
        for t in triangles:
            E = tuple(choose(t, 2))
            U = [add(constant(self.coords[rep(e)][0]), scale(axis(i), self.coords[rep(e)][1]))
                 for i, e in enumerate(E)]
            link = {}
            for r in exponents(self.D):
                if sum(r) == 0:
                    link[r] = {-1: 1}
                elif sum(r) == max(r):
                    k = max(r)
                    link[r] = self.pair_moments[rep(E[r.index(k)])][k]
                else:
                    link[r] = self.new()
            self.triples[t] = E, U, link
        for e in sorted(self.allowed):
            self.weak[e] = [self.new() for _ in range(5)]
        # Express T_j on the full edge interval in the normalized weak coordinate.
        x = add(constant((a-b)/(b-low), 1), scale(axis(0, n=1), (a-low)/(b-low)))
        basis = cheb(x, 4)
        for t, (E, U, link) in self.triples.items():
            if not all(e in edges for e in E):
                continue
            parts = {}
            for i, e in enumerate(E):
                q = rep(e)
                if q not in self.allowed:
                    continue
                W = self.weak[q]
                partial = {}
                for r in exponents(4):
                    if sum(r) == r[i]:
                        partial[r] = add(*(scale(W[k], v) for (k,), v in basis[r[i]].items()))
                    else:
                        partial[r] = self.new()
                parts[i] = partial
            strong = {r: sub(link[r], add(*(p[r] for p in parts.values()))) for r in exponents(4)}
            self.split[t] = strong, parts

    def block(self, n, entry):
        # Subtract a nonnegative form. Diagonals occur once, off-diagonals twice.
        F = next(self.factors)
        self.blocks += 1
        if F == []:
            return
        assert len(F) == n
        assert all(len(row) == len(F[0]) and all(type(x) is int for x in row) for row in F)
        for i in range(n):
            for j in range(i+1):
                v = sum(map(mul, F[i], F[j])) * (1 if i == j else 2)
                if v:
                    addto(self.residual, entry(i,j), -v)

    def scalar(self, v):
        self.block(1, lambda i, j: v)

    def gram(self, link, p, d, n=3):
        E = exponents(d, n)
        def entry(i, j):
            row = {}
            poly = times(times({E[i]: 1}, {E[j]: 1}), p)
            for k, c in poly.items():
                addto(row, link[k] if n == 3 else link[k[0]], c)
            return row
        self.block(len(E), entry)

    def counts_and_slopes(self):
        m = {e: x[0] for e, x in self.weak.items()}
        self.scalar(sub(scale(m[self.mark], multiplicity[self.mark]), {-1: 1}))
        self.scalar(sub({-1: 6}, add(*(scale(m[e], multiplicity[e]) for e in m))))
        for i in vertices:
            S = add(*(m[rep(edge(i,j))] for j in V if i != j and rep(edge(i,j)) in m))
            if S:
                self.scalar(sub({-1: sum(A[i])-4}, S))
        for e in sorted(self.weak):
            for sign in (-1, 0, 1):
                p = add(constant(n=1), scale(axis(0, n=1), sign))
                self.gram(self.weak[e], p, 2 - int(sign != 0), 1)
            row = {}
            for t, (_, parts) in self.split.items():
                E,U,_ = self.triples[t]
                cnt = len({move(t,g) for g in group})
                for j, partial in parts.items():
                    if rep(E[j]) != e:
                        continue
                    u,v = [U[k] for k in range(3) if k != j]
                    D = sub(add(constant(), U[j]), add(u, v))
                    P = add(D, scale(square(D), Q(-3,4)), scale(square(sub(u,v)), Q(3,5)))
                    for r, c in P.items():
                        addto(row, partial[r], c * Q(cnt, multiplicity[e]))
            self.scalar(row)

    def legendre(self):
        P = {}
        for e,(m,r) in self.coords.items():
            t = add(constant(m, 1), scale(axis(0, n=1), r))
            L = [constant(n=1), t]
            for k in range(1,10):
                L.append(scale(sub(scale(times(t,L[-1]),2*k+1),scale(L[-2],k)),Q(1,k+1)))
            P[e] = L
        for k in range(1,11):
            def entry(i,j):
                if i == j:
                    return {-1: 1}
                e = rep(edge(i,j))
                return add(*(scale(self.pair_moments[e][q],v) for (q,),v in P[e][k].items()))
            self.block(22, entry)

    @lru_cache(None)
    def root_data(self, i, j, z):
        t = tuple(sorted((i, j, z)))
        tr = rep(t)
        g = next(p for p in group if move(t,p) == tr)
        E, U, link = self.triples[tr]
        p,q = E.index(edge(g[i],g[j])), E.index(edge(g[i],g[z]))
        u,v,w = U[p],U[q],U[3-p-q]
        F = [constant(), sub(w, times(u,v))]
        G = times(sub(constant(),square(u)),sub(constant(),square(v)))
        for _ in range(2,self.d+1):
            F.append(sub(scale(times(F[1],F[-1]),2),times(G,F[-2])))
        return p,q,F,link

    def roots(self):
        for i in vertices:
            for k in range(self.d+1):
                F = [(None, 0)] if k == 0 else []
                F.extend((j,d) for j in V if j != i
                         for d in range(int(k==0),self.d-k+1))
                def entry(r,s):
                    j,p = F[r]
                    z,q = F[s]
                    if j is None:
                        return {-1: 1}
                    e = rep(edge(i,j))
                    if z is None:
                        return self.pair_moments[e][p]
                    if j == z:
                        m,t = self.coords[e]
                        x = add(constant(m,1),scale(axis(0,n=1),t))
                        diag = times({(p,):1}, {(q,):1})
                        for _ in range(k):
                            diag = times(diag, sub(constant(n=1),square(x)))
                        return add(*(scale(self.pair_moments[e][j0],v)
                                     for (j0,),v in diag.items()))
                    u,v,Qk,link = self.root_data(i,j,z)
                    poly = times(times(axis(u,p),axis(v,q)),Qk[k])
                    return add(*(scale(link[exp],cf) for exp,cf in poly.items()))
                self.block(len(F), entry)

    def intervals(self):
        for e in orbits:
            for sign in (-1,1):
                p = add(constant(n=1), scale(axis(0,n=1),sign))
                self.gram(self.pair_moments[e], p, 9, 1)
        for t,(E,U,link) in self.triples.items():
            self.gram(link, constant(), self.d)
            self.gram(link, determinant(U), self.d-2)
            for i in range(3):
                self.gram(link, add(constant(),axis(i)), self.d-1)
                self.gram(link, sub(constant(),axis(i)), self.d-1)
            if t not in self.split:
                continue
            H = determinant([scale(sub(u,constant(h*h)),1/(1-h*h)) for u in U])
            self.gram(link,H,self.d-2)
            strong,parts = self.split[t]
            for pos, part in [(None,strong), *parts.items()]:
                self.gram(part,constant(),2)
                for j,u in enumerate(U):
                    lo,hi = ((a,b) if pos is None else ((low,a) if pos == j else (rim,b)))
                    self.gram(part,scale(sub(u,constant(lo)),4),1)
                    self.gram(part,scale(sub(constant(hi),u),4),1)
                self.gram(part,H,0)

    def check(self):
        self.initialize()
        if self.angles is not None:
            import angbound
            angbound.charge(self,self.angles)
        self.counts_and_slopes()
        self.legendre()
        self.roots()
        self.intervals()
        # Collapse coefficients on equal moments of any stabilizer image.
        for t,(E,U,link) in self.triples.items():
            axes=[tuple(E.index(move(e,g)) for e in E) for g in group if move(t,g)==t]
            if len(axes)==1: continue
            for r in exponents(self.D):
                if sum(r)==max(r): continue
                q=min(tuple(r[j] for j in p) for p in axes)
                if q==r: continue
                i=next(iter(link[r]))
                j=next(iter(link[q]))
                self.residual[j]+=self.residual.pop(i,0)
        assert next(self.factors, None) is None
        assert all(type(v) in (int,Q) for v in self.residual.values())
        loss = sum(abs(v) for i,v in self.residual.items() if i != -1)
        B = Q(self.residual[-1] - loss) / self.unit
        print("degree",self.D,"blocks",self.blocks,"moments",self.n,
              "bound_floor_16",B*10**16//1,"residual_loss_ceil_16",-(-loss*10**16//self.unit))
        assert B > upper
        print("PASS strict energy exclusion for first weak orbit", self.mark)
        return B


if __name__ == "__main__":
    import sys
    from cut import verify
    verify()
    check_graph()
    for arg in sys.argv[1:] or ("2", "3", "4"):
        Checker(HERE / f"case{arg}.xz", int(arg)).check()
