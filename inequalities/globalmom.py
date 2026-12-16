"""Numerical proposal of all degree-four scalar, alternating and traceless moments."""
from lifts import *
from collections import defaultdict

def characters():
    m=len(group)
    assert m in (1,2,4)
    for x in product((1,-1),repeat=m-1):
        s=dict(zip(group,(1,)+x))
        if all(s[g]*s[h]==s[tuple(g[i] for i in h)] for g in group for h in group):
            yield s

class Global(Lifts):
    @lru_cache(None)
    def two(self,e,f):
        e,f=min(tuple(sorted((move(e,g),move(f,g)))) for g in group)
        return super().two(e,f)
    @lru_cache(None)
    def scalar(self,e,f):
        if not e:return self.t(*f) if f else unit()
        if not f:return self.t(*e)
        return self.two(e,f)
    @lru_cache(None)
    def skew(self,e,f):
        i,j=e;k,l=f
        return sub(self.prod(i,k,j,l),self.prod(i,l,j,k))
    @lru_cache(None)
    def traceless(self,e,f):
        i,j=e;k,l=f
        return many(scale(self.prod(i,k,j,l),Q(1,2)),scale(self.prod(i,l,j,k),Q(1,2)),scale(self.prod(i,j,k,l),-Q(1,3)))
    def simple(self):
        Split.simple(self)
        self.aux={}
        sel=list(orbits)
        for c in characters():
            for z,fun,U in [('0',self.scalar,[()]+sel),('1',self.skew,sel),('2',self.traceless,[(i,i) for i in vertices]+sel)]:
                basis={}
                for e in U:
                    a=defaultdict(int)
                    for g,p in c.items():
                        y=tuple(g[i] for i in e)
                        a[tuple(sorted(y))]+=p*(signature(y) if z=='1' else 1)
                    if any(a.values()): basis[e]=a
                L=list(basis)
                self.block(len(L),('all',z,tuple(c.values())))
                for a,i in enumerate(L):
                    for b,j in enumerate(L[:a+1]):
                        r={}
                        for h,v in basis[j].items():
                            if v:addto(r,fun(i,h),v/len(group))
                        self.row(a,b,r)
