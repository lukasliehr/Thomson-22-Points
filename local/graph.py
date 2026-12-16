"""Arb matrix helpers adapted from the Worldstream study."""
from flint import arb as A, arb_mat as M, ctx
from local import normed
from itertools import combinations
from collections import Counter

if not __debug__: raise RuntimeError('Assertions must be enabled')
ctx.prec=420
def automorphisms(g):
    n=len(g)
    def recurse(c,d):
        while True:
            l,r=[],[]
            for colors,sigs in ((c,l),(d,r)):
                for i,row in enumerate(g):
                    sigs.append((colors[i],tuple(sorted((b,colors[j]) for j,b in enumerate(row)))))
            if Counter(l)!=Counter(r): return
            rank={v:i for i,v in enumerate(sorted(set(l)))}
            old=len(set(c))
            c,d=([rank[v] for v in arr] for arr in (l,r))
            if len(rank)==old: break
        if old==n:
            p=[d.index(k) for k in c]
            assert all(g[i][j]==g[p[i]][p[j]] for i in range(n) for j in range(n))
            yield tuple(p)
            return
        _,k=min((a,k) for k,a in Counter(c).items() if a>1)
        i=c.index(k)
        for j in range(n):
            if d[j]==k: yield from recurse(c[:i]+[old]+c[i+1:],d[:j]+[old]+d[j+1:])
    yield from recurse([0]*n,[0]*n)
