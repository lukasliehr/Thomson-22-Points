"""Experimental search only."""
from condition import *
from functools import lru_cache

class Lifts(Split):
    @lru_cache(None)
    def t(self,i,j):
        if i==j:return unit()
        e=edge(i,j);lo,hi=dom0(e,0)
        return many(unit(c=(lo+hi)*Q(1,2)),scale(self.pair(e,0,1),(hi-lo)*Q(1,2)))
    @lru_cache(None)
    def two(self,e,f):
        if e==f:
            u=normed(e,0,0,1)
            return many(*(scale(self.pair(e,0,r),z) for (r,),z in square(u).items()))
        if len(set(e+f))==3 and rep(tuple(sorted(set(e+f)))) in self.tri:
            i=next(iter(set(e).intersection(f)))
            j,k=sum(e)-i,sum(f)-i
            T,u,v=self.tripledata(i,j,k);s=(0,0,0)
            return T.eval(s,mm(T.norm[s][u],T.norm[s][v]))
        r=min(tuple(sorted((move(e,g),move(f,g)))) for g in group)
        if r not in self.aux:self.aux[r]=unit(self.new())
        return self.aux[r]
    def prod(self,i,j,k,l):
        if i==j:return self.t(k,l)
        if k==l:return self.t(i,j)
        return self.two(edge(i,j),edge(k,l))
    def second(self,e,w):
        k=[j for j,s in enumerate(e) if s]
        if len(k)==2 and sum(e)==2:
            x,y=[edge(*(w[r] for r in E6[j])) for j in k]
            if set(x)&set(y):return
            key=min(tuple(sorted((move(x,g),move(y,g)))) for g in group)
            if key not in self.aux:return
            t=self.two(x,y)
            a,b=dom0(x,0);d,f=dom0(y,0)
            c=(a+b)*.5;r=(b-a)*.5
            m=(d+f)*.5;s=(f-d)*.5
            return scale(many(t,scale(self.t(*x),-m),scale(self.t(*y),-c),unit(c=c*m)),1/(r*s))
