"""Numerical moment lift on the four labels of the two faces at an edge."""
from cases import *
from functools import lru_cache
import numpy as np
from itertools import permutations
E6=[(i,j) for i in range(4) for j in range(i+1,4)]
from quadset import select
HSET=select(os.getenv("FAR",""))
def isface(w,q):
    return all(A[w[i]][w[j]] for i,j in choose(q,2))

def signature(p):
    return (-1)**sum(x>y for i,x in enumerate(p) for y in p[i+1:])
def minor(U,ra=(),cb=()):
    rows=[i for i in range(4) if i not in ra]
    cols=[i for i in range(4) if i not in cb]
    out={}
    for c in permutations(cols):
        t=mul(*[U[i][j] for i,j in zip(rows,c)])
        addto(out,t,signature(c)*(-1)**(sum(ra)+sum(cb)))
    return out
@lru_cache(None)
def key6(ex):
    hit={x for e,k in zip(E6,ex) if k for x in e}
    n=len(hit)
    q=sorted(hit)
    return n,q,[ex[E6.index(e)] for e in choose(q,2)]
def six(m,H):
    w=H
    return w,tuple(edge(w[i],w[j]) for i,j in E6)
class Hinge(Hybrid):
    def minors(self):
        for e in orbits:
            if os.environ.get("GATES")=="1" and e not in self.O and not A[e[0]][e[1]]:
                import gate
                mom=[self.pair(e,0,j) for j in range(6)]
                mass={k:unit(j) for k,j in self.O.items()}
                for q,v in enumerate(gate.blocks(e,A,neigh,rep,mass,mom,lambda:unit(self.new()),dom0(e,0),Q)):
                    self.block(len(v),('loss',e,q),('minor',e))
                    for i,row in enumerate(v):
                        for j,z in enumerate(row):self.row(i,j,z)

            for s in both(e):
                for sign in (-1,1):
                    self.block(self.L,('minor',e,s,sign),('minor',e))
                    for i,j,p in weight(self.L-1,1,many(const(k=1),scale(axis(0,k=1),sign))):
                        r={}
                        for (z,),cf in p.items():addto(r,self.pair(e,s,z),cf)
                        self.row(i,j,r)
    def simple(self):
        super().simple()
        if os.getenv('LOCAL')=='1':
            from price import impose
            impose(self)
    def hinge(self,H):
        w,E=six(self,H)
        K=6
        order=int(os.environ.get("JOIN",'2'))
        link={}
        c1=const(k=K)
        U=[[c1]*4 for _ in range(4)]
        for t,(i,j) in enumerate(E6):U[i][j]=U[j][i]=normed(E[t],0,t,K)
        D=minor(U)
        pivot=None
        if not os.getenv('NOD'):
            pivot=max([e for e in D if key6(e)[0]==4 and sum(e)==4],key=lambda e:abs(D[e]))
            assert abs(D[pivot])>1.e-6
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
            else:
                v=self.second(e,w) if hasattr(self,'second') else None
                if v is None:v=unit(self.new())
            link[e]=v
        def value(poly):
            r={}
            for e,c in poly.items():addto(r,link[e],c)
            return r
        if pivot is not None:
            v=D.pop(pivot)
            link[pivot]=scale(value(D),-1/v)
        def gram(name,d,p):
            self.block(len(exps(d,6)),('quad',H,name),('hinge',H))
            for i,j,expr in weight(d,6,p):self.row(i,j,value(expr))
        polar=os.getenv('POLAR')=='1'
        if not polar:gram('unit',2,const(k=6))
        if os.getenv('ENDPTS'):
            for j in range(6):
                gram(('int',j),1,sub(c1,square(axis(j,k=6))))
        if not os.getenv('NOSIGN') and isface(w,[0,1,2]) and isface(w,[0,1,3]):
            Qd=minor(U,(2,),(3,))
            gram('sign',0,sub(Qd,const(.047,k=6)))
        if polar:
            from orient import orientation
            orientation(self,U,value,link,H,E)
            return
        if os.getenv('COMPOUND'):
            basis=[const(k=6)]+[axis(i,k=6) for i in range(6)]
            for typ in os.getenv('COMPOUND'):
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
        if os.getenv('RICH'):
            basis=[const(k=6)]+[axis(i,k=6) for i in range(6)]
            for typ in os.getenv('RICH'):
                if typ=='A':
                    L=[((i,),p) for i in range(4) for p in basis]
                    for j in range(6):
                        for sign in (-1,1):
                            v=many(c1,scale(basis[1+j],sign))
                            self.block(len(L),('quad',H,'sub',j,sign),('hinge',H))
                            for a,(e,p) in enumerate(L):
                                for b,(f,q) in enumerate(L[:a+1]):
                                    self.row(a,b,value(mm(mm(U[e[0]][f[0]],v),mm(p,q))))
                if typ=='T':
                    elems=E6+[(i,i) for i in range(4)]
                    L=[(e,p) for e in elems for p in basis]
                    self.block(len(L),('quad',H,'tensor'),('hinge',H))
                    for a,(e,p) in enumerate(L):
                        i,j=e
                        for b,(f,q) in enumerate(L[:a+1]):
                            k,l=f
                            u=many(scale(mm(U[i][k],U[j][l]),.5),scale(mm(U[i][l],U[j][k]),.5),scale(mm(U[i][j],U[k][l]),-1./3))
                            self.row(a,b,value(mm(u,mm(p,q))))
    def build(self):
        super().build()
        self.hh=set();self.qrdata=[]
        for H in HSET:self.hinge(H)
    def numerical(self):
        f=super().numerical()
        if self.hh:
            import numpy as np
            self.hh.discard(-1)
            f.core=np.union1d(f.core,np.array(list(self.hh),dtype=int))
            f.coreid[:]=-1;f.coreid[f.core]=np.arange(len(f.core))
            f.local=[(k,t,p[f.coreid[p]<0]) for k,t,p in f.local]
        if os.getenv('REDUCE'):
            from reduce import transform
            return transform(f)
        return f
