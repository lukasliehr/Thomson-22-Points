"""Matrix-valued conditional Delaunay and lost-rim inequalities."""
from collections import defaultdict


def matrices(Q, mul, allowed, rep, group, move, faces):
    def linear(*terms):
        p = defaultdict(int)
        for coeff, poly in terms:
            for k, v in poly.items():
                p[k] += coeff * v
        return dict(p)

    def square(p):
        return mul(p, p)

    def size(e):
        return len({move(e, g) for g in group})

    one = {(0, 0, 0): Q(1)}
    half = Q(1,2)
    lo, a, r, s, b = [Q(n, 1000000) for n in (334978, 475000, 515000, 626000, 795000)]
    forms = defaultdict(lambda: defaultdict(int))
    touched = set()
    for t, E, coords, parts in faces:
        U = [{(0,0,0): (x+y)*half,
              tuple(int(i==j) for j in range(3)): (y-x)*half}
             for i, (x, y) in enumerate(coords)]
        for i, edge in enumerate(E):
            e = rep(edge)
            touched.add(e)
            weight = Q(size(t),size(e))
            u, v = [U[k] for k in range(3) if k != i]
            for j, J in parts:
                def add(tag, order, P):
                    row = forms[e, tag, order]
                    for exp, c in P.items():
                        for z, k in J[exp].items():
                            row[z] += weight * c * k
                if i == j:
                    x = linear((2/(a-lo), U[i]), (-(a+lo)/(a-lo), one))
                    D = linear((1,one), (1,U[i]), (-1,u), (-1,v))
                    R2 = square(linear((1,u), (-1,v)))
                    P = linear((1,D), (-Q(3,4), square(D)), (Q(3,5), R2))
                    add(0, 0, P)
                    add(0, 1, mul(P,x))
                    add(0, 2, mul(P,square(x)))
                    add(1, 0, mul(P, linear((1,one), (-1,square(x)))))
                    add(2, 0, linear((1,D), (Q(66,100),square(R2))))
                else:
                    x = linear((2/(b-a), U[i]), (-(a+b)/(b-a), one))
                    # The indicator of a weak rim in a face counts one lost neighbor.
                    for tag, base, rate in ((3,a,r-a), (4,2*r-s,s-r)):
                        P = linear((half,U[i]), (-half*base-rate*(j is not None),one))
                        for d in range(4):
                            add(tag, d, P)
                            if d<3:
                                P = mul(P,x)
    for e in sorted(touched):
        if e in allowed:
            yield [[forms[e,0,0]], [forms[e,0,1], forms[e,0,2]]]
            yield [[forms[e,1,0]]]
            yield [[forms[e,2,0]]]
        for tag in (3,4):
            for sign in (-1,1):
                def entry(d):
                    return linear((1, forms[e,tag,d]), (sign, forms[e,tag,d+1]))
                yield [[entry(0)], [entry(1),entry(2)]]


def impose(M, faces):
    import state as state
    for i, v in enumerate(matrices(state.Q, state.mm, M.O, state.rep, state.group, state.move, faces)):
        M.block(len(v), ('rim', i))
        for j, row in enumerate(v):
            for k, z in enumerate(row):
                M.row(j,k,z)
