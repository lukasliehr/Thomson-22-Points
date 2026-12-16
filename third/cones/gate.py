"""One-pair marginal restrictions from the possible numbers of lost contacts."""
from itertools import product


def lp(items):
    d = {}
    for s, q in items:
        for i, v in q.items():
            d[i] = d.get(i, 0) + s*v
    return {i: v for i, v in d.items() if v}


def minus(a, b):
    return lp([(1, a), (-1, b)])


def plus(*v):
    return lp((1, x) for x in v)


def blocks(e, A, neighbors, rep, mass, mom, new, interval, Q, n=3):
    C = neighbors[e]
    c = len(C)
    if c not in (1, 2):
        return
    possible = []
    for i in C:
        eligible = []
        for j in e:
            edge = rep(tuple(sorted((i, j))))
            if edge in mass:
                eligible.append(mass[edge])
        if eligible:
            possible.append((eligible, sum(A[i])))
    if not possible:
        return

    # A path is lost when either spoke is weak. If the two spoke events
    # are disjoint on each path, eliminate one extra mass by equality.
    steps = len(possible)
    exact = all(len(v) == 1 or d <= 5 for v, d in possible)
    W = plus(*(q for v, d in possible for q in v))
    Y = {k: {} for k in range(steps + 1)}
    for k in range(1, steps + 1):
        if k != 1 or not exact:
            Y[k][0] = new()
    if exact:
        Y[1][0] = minus(W, lp((k, Y[k][0]) for k in range(2, steps + 1)))
    Y[0][0] = minus({-1: Q(1)}, plus(*(Y[k][0] for k in range(1, steps + 1))))
    lost = lp((k, Y[k][0]) for k in range(1, steps + 1))
    if not exact:
        yield [[minus(W, lost)]]
        for choice in product(*[v for v, d in possible]):
            yield [[minus(lost, plus(*choice))]]
    if steps == 2:
        for v, _ in possible:
            yield [[minus(plus(*v), Y[2][0])]]
            for q in v:
                yield [[minus(minus({-1: Q(1)}, q), Y[0][0])]]
        # A weak joining diagonal forces four strong spokes.
        joining = rep(tuple(sorted(C)))
        if A[C[0]][C[1]] and joining in mass:
            yield [[minus(Y[0][0], mass[joining])]]

    # Assign all but one conditional moment freely, then use the total.
    lo, hi = interval
    for p in range(1, 2*n):
        for k in range(1, steps + 1):
            Y[k][p] = new()
        Y[0][p] = minus(mom[p], plus(*(Y[k][p] for k in range(1, steps + 1))))
    a = Q(475, 1000)
    b = Q(795, 1000)
    for k in range(steps + 1):
        u = c-k
        a0 = max(lo, 2*u*a*a/(1 + (u-1)*b) - 1)
        b0 = (Q(115, 1000), Q(435, 1000), a)[u]
        xl = (2*a0-hi-lo)/(hi-lo)
        xr = (2*b0-hi-lo)/(hi-lo)
        for t, s in [(-xl, Q(1)), (xr, Q(-1))]:
            # (t+s*x) T_i T_j in the unconditional pair coordinate.
            def entry(i, j):
                return lp((w, Y[k][p]) for g in (i+j, abs(i-j))
                          for w, p in [(t*Q(1,2), g), (s*Q(1,4), g+1), (s*Q(1,4), abs(g-1))])
            yield [[entry(i, j) for j in range(i+1)] for i in range(n)]
