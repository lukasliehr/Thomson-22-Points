"""Experimental linkage of central patch moments to global products."""
from condition import *
class Merge(Split):
    def hinge(self,H):
        _, E = six(self,H)
        if rep(E[0]) not in self.O:return Hinge.hinge(self,H)
        J=face_table(self,H)
        link={}
        U=[[const(k=6)]*4 for _ in range(4)]
        for t,(i,j) in enumerate(E6):
            U[i][j]=U[j][i]=normed(E[t],0,t,6)
        D=minor(U)
        pivot=max((e for e in D if key6(e)[0]==4 and sum(e)==4),key=lambda e:abs(D[e]))
        for e in exps(4,6):
            if e==pivot:continue
            n,S,x=key6(e)
            if not n:
                v=unit()
            elif n==2:
                v=self.pair(edge(H[S[0]],H[S[1]]),0,x[0])
            elif n==3 and (isface(H,S) or sum(x)<=2):
                vertex=tuple(sorted(H[i] for i in S))
                r=rep(vertex)
                T=self.tri[r]
                g=next(p for p in group if move(vertex,p)==r)
                z=[0]*3
                for (i,j),k in zip(choose(S,2),x):
                    z[T.E.index(edge(g[H[i]],g[H[j]]))]=k
                v=T.link[(0,0,0),tuple(z)]
                self.hh.update(v)
            else:
                v=self.second(e,H)
                if v is None:v=unit(self.new())
            link[e]=v
            if e not in J:J[e]=unit(self.new())
        s=D.pop(pivot)
        for X in (J,link):
            z={}
            for e,c in D.items():addto(z,X[e],-c/s)
            X[pivot]=z
        self.conditional(H,E,U,J,True)
        self.conditional(H,E,U,{e:sub(v,J[e]) for e,v in link.items()},False)
