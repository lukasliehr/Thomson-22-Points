"""Numerical proposal on the singleton marking. Acceptance uses verify.py."""
import os
from pathlib import Path
import runpy
import mesh
ROOT=Path(__file__).resolve().parents[1]
W={(8,15)}

def cuts(raw):
    return {tuple(map(int,part.split('-')[:2])):tuple(map(int,part.split('-')[2:]))
            for part in raw.split(',') if part}
CUTS=cuts(os.getenv('CUTS',''))
orig=mesh.group_of
mesh.group_of=lambda g:[p for p in orig(g) if {mesh.move(e,p) for e in W}==W and
    {mesh.move(e,p):t for e,t in CUTS.items()}==CUTS]
import state as s
import cases
T=set(cases.E0)
G=T-W
s.active=set()
cases.ACTIVE.clear()
from state import *
N=[{j for j in V if i!=j and edge(i,j) in G} for i in V]
sides={edge(i,j)for e in W for i in e for j in neigh[e]}

@lru_cache(None)
def interval(e,flag=0):
    if e in CUTS:return tuple(Q(v,1000) for v in CUTS[e])
    if e in W:return l,a
    if e in G:return (rim if e in sides else a),b
    u,v=e
    common=N[u]&N[v]
    lo=-1
    via=sorted((sum(interval(edge(i,j))[0] for i in e)for j in neigh[e]),reverse=True)
    for k in range(1,len(via)+1):
        lo=max(lo,sum(via[:k])**2/(2*k*(1+(k-1)*b))-1)
    return lo, [Q(115,1000),Q(435,1000),a][len(common)]
s.dom=cases.dom0=interval
s.triples=[t for t in s.triples if sum(e in T for e in choose(t,2))>=2]
from condition import Hinge, Split, key6, E6, minor, HSET, isface
import full,price,numpy as np
S=(0,0,0)


class Sharp(Hinge):
    def __init__(self,D,L):
        Model.__init__(self,D,L)
        for R in self.tri.values():
            R.face=all(e in T for e in R.E)
        assert not self.O
    def simple(self):
        def faces():
            for t,R in self.tri.items():
                if R.face:
                    j=next((k for k,e in enumerate(R.E) if e in W),None)
                    yield t,R.E,tuple(interval(e) for e in R.E),[(j,{e:R.link[S,e] for e in exps(4)})]
        for q in price.apply(Q,mm,vertices,{rep(e)for e in W},rep,group,move,faces()):
            self.block(1,('angle',));self.row(0,0,q)
    def hinge(self,H):
        if H[:2] not in W:return Hinge.hinge(self,H)
        E=[edge(H[i],H[j])for i,j in E6]
        link={}
        U=[[const(k=6)]*4 for _ in range(4)]
        for t,(i,j) in enumerate(E6):U[i][j]=U[j][i]=normed(E[t],0,t,6)
        D=minor(U)
        pivot=max((e for e in D if key6(e)[0]==4 and sum(e)==4),key=lambda e:abs(D[e]))
        for e in exps(4,6):
            if e==pivot:continue
            n,q,x=key6(e)
            if n==0:v=unit()
            elif n==2:v=self.pair(edge(H[q[0]],H[q[1]]),0,x[0])
            elif n==3 and (isface(H,q) or sum(x)<=2):
                vertex=tuple(sorted(H[i] for i in q))
                r=rep(vertex);R=self.tri[r]
                g=next(p for p in group if move(vertex,p)==r)
                u=[0,0,0]
                for (i,j),k in zip(choose(q,2),x):
                    u[R.E.index(edge(g[H[i]],g[H[j]]))]=k
                v=R.link[S,tuple(u)]
                self.hh.update(v)
            else:v=unit(self.new())
            link[e]=v
        z=D.pop(pivot)
        link[pivot]=many(*(scale(link[e],-c/z) for e,c in D.items()))
        Split.conditional(self,H,E,U,link,True)
    def build(self):
        self.simple()
        self.zonal()
        self.roots()
        self.minors()
        self.hh=set()
        for R in self.tri.values():R.grams()
        for H in HSET:self.hinge(tuple(H))


if __name__=="__main__":
    full.Full=Sharp
    runpy.run_path(str(ROOT/'third/fhl.py'))
