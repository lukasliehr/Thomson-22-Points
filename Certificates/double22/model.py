"""Numerical proposal only. The independent proof reader is verify.py."""
import sys,os
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(ROOT/p) for p in ['third','third/cones','next/hybrid']]
os.environ.update(ROW='264',PROFILE='spokes')
import mesh
mesh.group_of=lambda g:[tuple(mesh.V)]
from state import *
import state
from hinge import E6,key6,minor
import price
MESH=set(active)
state.active=set()
state.triples=[t for t in triples if sum(e in MESH for e in choose(t,2))>=2]
W={(3,11),(8,15)}
K=MESH-W
def intervals():
    box={}
    for e in MESH:
        count=sum(any(edge(i,j) in W for i in e) for j in neigh[e])
        assert count<=1
        box[e]=(l,a) if e in W else (rim if count else a,b)
    for e in pairs:
        if e in MESH:continue
        common=sum(all(edge(i,j) in K for i in e) for j in neigh[e])
        hi=(Q(115,1000),Q(435,1000),a)[common]
        lo=Q(-1)
        vals=sorted((sum(box[edge(i,j)][0] for i in e) for j in neigh[e]),reverse=True)
        for k in range(1,len(vals)+1):
            lo=max(lo,sum(vals[:k])**2/(2*k*(1+(k-1)*b))-1)
        box[e]=lo,hi
    return box
boxes=intervals()
def narrow():
    cuts=[list(map(int,p.split(','))) for p in os.getenv('CUT','').split('/') if p]
    for i,j,z in cuts:
        assert (i,j) in K
        lo,hi=boxes[i,j]
        assert z and lo<Q(abs(z),1000)<hi
        boxes[i,j]=(Q(z,1000),hi) if z>0 else (lo,Q(-z,1000))
    return cuts

def dom(e,flag):
    assert not flag
    return boxes[e]
state.dom=dom

class Fixed(state.Model):
    def __init__(self,D=6,L=9):
        super().__init__(D,L)
        for T in self.tri.values():T.face=set(T.E)<=MESH
    def angles(self):
        def faces():
            for t,T in self.tri.items():
                if T.face:
                    j=next((k for k,e in enumerate(T.E) if e in W),None)
                    yield t,T.E,tuple(boxes[e] for e in T.E),[(j,{exp:T.link[(0,0,0),exp] for exp in exps(4)})]
        for j,r in enumerate(price.apply(Q,mm,vertices,sorted(W),rep,group,move,faces())):
            self.block(1,('angle',j))
            self.row(0,0,r)
    def hinge(self,H):
        E=tuple(edge(H[i],H[j]) for i,j in E6)
        c1=const(k=6)
        U=[[c1]*4 for _ in range(4)]
        for t,(i,j) in enumerate(E6):U[i][j]=U[j][i]=normed(E[t],0,t,6)
        D=minor(U)
        pivot=max((e for e in D if key6(e)[0]==4 and sum(e)==4),key=lambda e:(abs(D[e]),e))
        link={}
        for e in exps(4,6):
            if e==pivot:continue
            n,q,x=key6(e)
            if n==0:v=unit()
            elif n==2:v=self.pair(edge(H[q[0]],H[q[1]]),0,x[0])
            elif n==3 and (sum(x)<=2 or all(A[H[i]][H[j]] for i,j in choose(q,2))):
                T=self.tri[tuple(sorted(H[i] for i in q))]
                v=T.link[(0,0,0),tuple(e[E.index(k)] for k in T.E)]
            else:v=unit(self.new())
            link[e]=v
        def value(poly):
            r={}
            for e,c in poly.items():addto(r,link[e],c)
            return r
        v=D.pop(pivot)
        link[pivot]=scale(value(D),-1/v)
        def gram(name,d,p):
            self.block(len(exps(d,6)),('quad',H,name),('hinge',H))
            for i,j,expr in weight(d,6,p):self.row(i,j,value(expr))
        gram('unit',2,c1)
        for j in range(6):
            gram(('int',j),1,sub(c1,square(axis(j,k=6))))
        gram('sign',0,sub(minor(U,(2,),(3,)),const(Q(47,1000),k=6)))
        basis=[c1]+[axis(i,k=6) for i in range(6)]
        if E[0] in W:
            for i in range(4):
                t=many(*(minor(U,(i,),(j,)) for j in range(4)))
                t=scale(t,1 if i>=2 else -1)
                for k,s in product(range(6),(-1,1)):
                    gram(('support',i,k,s),0,mm(t,many(c1,scale(basis[1+k],s))))
            rim_sum=many(*(U[i][j] for i,j in E6[1:5]))
            gram('d0',1,many(const(Q(513,256),k=6),scale(U[0][1],2),scale(rim_sum,-1)))
            gram('d1',1,many(const(Q(9,32),k=6),scale(U[0][1],Q(15,32)),scale(U[2][3],-1)))
        F=[(e,p) for e in E6 for p in basis]
        self.block(len(F),('quad',H,'cross'),('hinge',H))
        for i,((i1,i2),p) in enumerate(F):
            for j,((j1,j2),q) in enumerate(F[:i+1]):
                u=sub(mm(U[i1][j1],U[i2][j2]),mm(U[i1][j2],U[i2][j1]))
                self.row(i,j,value(mm(u,mm(p,q))))
        L=[(i,p) for i in range(4) for p in basis]
        weights=[many(c1,scale(basis[1+j],s)) for j,s in product(range(6),(-1,1))]
        for k,v in enumerate(weights):
            self.block(len(L),('quad',H,'v',k),('hinge',H))
            for i,(i1,p) in enumerate(L):
                for j,(j1,q) in enumerate(L[:i+1]):
                    self.row(i,j,value(mm(mm(U[i1][j1],v),mm(p,q))))
    def t(self,i,j,r=1):
        if i==j:return unit()
        e=edge(i,j);u=normed(e,0,0,1)
        return many(*(scale(self.pair(e,0,d),c) for (d,),c in mul(*([u]*r)).items()))
    def frames(self):
        for v in vertices:
            def entry(i,j):
                if i==v:return self.t(v,j)
                if j==v:return self.t(v,i)
                if i==j:return self.t(v,j,2)
                t=tuple(sorted((v,i,j)))
                if t not in self.tri:return unit(self.new())
                T,p,q=self.tripledata(v,i,j)
                z=(0,0,0)
                return T.eval(z,mm(T.norm[z][p],T.norm[z][q]))
            uv={(i,j):entry(i,j) for i in V for j in range(i+1)}
            for q in (0,1):
                I=[i for i in V if not q or i!=v]
                self.block(len(I),('frame',v,q),('frame',v))
                for i,u in enumerate(I):
                    for j,w in enumerate(I[:i+1]):
                        a0=uv[u,w]
                        self.row(i,j,sub(self.t(u,w),a0) if q else a0)
    def build(self):
        self.angles()
        self.zonal()
        self.roots()
        self.minors()
        for T in self.tri.values():T.grams()
        for e in sorted(MESH):self.hinge((*e,*neigh[e]))
        self.frames()
    def numerical(self):
        from reduce import transform
        return transform(super().numerical())
