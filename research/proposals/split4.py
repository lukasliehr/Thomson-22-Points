"""Numerical prototype. Condition the moments of a complete pair of triangles."""
from full import *
def local_table(B,H):
    a0,b0,c0,d0=H
    key=rep(edge(a0,b0))
    if key not in B.O:return None
    if not isface(H,(0,1,2)) or not isface(H,(0,1,3)):return None
    J={}
    for e in exps(4,6):
        n,q,x=key6(e)
        if 2 in q and 3 in q:continue
        qq=[0,1,3 if 3 in q else 2]
        t=tuple(sorted(H[i] for i in qq));r=rep(t);T=B.tri[r]
        g=next(p for p in group if move(t,p)==r)
        j=T.E.index(edge(g[a0],g[b0]))
        z=[0]*3
        for i,k in choose(qq,2):
            z[T.E.index(edge(g[H[i]],g[H[k]]))]=e[E6.index((i,k))]
        J[e]=T.weak[j][tuple(z)]
        B.hh.update(J[e])
    return J
class Split(Full):
    def hinge(self,H):
        J=local_table(self,H)
        if J is None:return super().hinge(H)
        w,E=six(self,H)
        K=6
        order=int(os.environ.get("JOIN",'2'))
        link={}
        c1=const(k=K)
        U=[[c1]*4 for _ in range(4)]
        for t,(i,j) in enumerate(E6):U[i][j]=U[j][i]=normed(E[t],0,t,K)
        D=minor(U)
        pivot=max([e for e in D if key6(e)[0]==4 and sum(e)==4],key=lambda e:abs(D[e]))
        for e in exps(4,6):
            if e==pivot:continue
            n,q,x=key6(e)
            if n==0:v=unit()
            elif n==2:v=self.pair(edge(w[q[0]],w[q[1]]),0,x[0])
            elif n==3 and (isface(w,q) or sum(x)<=order):
                vertex=tuple(sorted(w[i] for i in q))
                r=rep(vertex)
                T=self.tri[r]
                g=next(p for p in group if move(vertex,p)==r)
                u=[0,0,0]
                for (i,j),k in zip(choose(q,2),x):
                    u[T.E.index(edge(g[w[i]],g[w[j]]))]=k
                v=T.link[(0,0,0),tuple(u)]
                self.hh.update(v)
            else:v=unit(self.new())
            link[e]=v
            if e not in J:J[e]=unit(self.new())
        s=D.pop(pivot)
        for link0 in (J,link):
            z={}
            for e,c in D.items():addto(z,link0[e],-c/s)
            link0[pivot]=z
        for ix,L in enumerate((J,{e:sub(v,J[e]) for e,v in link.items()})):
            def value(poly):
                r={}
                for e,c in poly.items():addto(r,L[e],c)
                return r
            def gram(name,d,p):
                self.block(len(exps(d,6)),('quad',H,name),('hinge',H))
                for i,j,expr in weight(d,6,p):self.row(i,j,value(expr))
            gram('unit',2,c1)
            for k,(i,j) in enumerate(E6):
                lo,hi=dom0(E[k],0)
                if k==0:lo,hi=(l,a) if not ix else (a,b)
                elif not ix and k<5:lo=rim
                T=U[i][j]
                gram(('int',k),1,scale(mm(sub(T,const(lo,k=6)),sub(const(hi,k=6),T)),4/(hi-lo)**2))
            gram('sign',0,sub(minor(U,(2,),(3,)),const(.047,k=6)))
            basis=[const(k=6)]+[axis(i,k=6) for i in range(6)]
            for typ in '12':
                elems=[(i,) for i in range(4)] if typ=='1' else E6
                F=[(e,p) for e in elems for p in basis]
                self.block(len(F),('quad',H,'spin'+typ),('hinge',H))
                for i,(e,p) in enumerate(F):
                    for j,(g,q) in enumerate(F[:i+1]):
                        if typ=='1':u=U[e[0]][g[0]]
                        else:
                            a1,a2=e;b1,b2=g
                            u=sub(mm(U[a1][b1],U[a2][b2]),mm(U[a1][b2],U[a2][b1]))
                        self.row(i,j,value(mm(u,mm(p,q))))
