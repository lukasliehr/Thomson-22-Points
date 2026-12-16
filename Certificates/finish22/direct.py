"""Cross-check a final inequality with the separate exact state algebra.

This program reads the saved factors directly, without calling the primary
verifier. The two checkers share mesh decoding, dyadic transport and angular
tables. Use a fresh process for each graph subgroup.
"""
from pathlib import Path
import sys
import os
import lzma

if not __debug__ or len(sys.argv)!=3 or sys.argv[1]!='--check':
    raise RuntimeError('use python3 -B finish22/direct.py --check file.qx')
path=Path(sys.argv[2])
ROOT=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(ROOT/p) for p in ('third','third/cones','next/hybrid')]
from transport import decode
import mesh
data=decode(lzma.decompress(path.read_bytes()))
double='cut' in data
os.environ.update(ROW='264',PROFILE='spokes')
if double:
    assert data['cut'] in ([[0,6,-550]],[[0,6,550]]) and data['settings']=={}
    assert data['L']==9 and data['D']==8
    weak={(3,11),(8,15)}
    bounds={(0,6):(475,550) if data['cut'][0][-1]<0 else (550,795)}
else:
    assert data['weak']==[[8,15]] and data['profile']=='spokes' and data['row']==264
    weak={(8,15)}
    bounds={(i,j):(l,h) for i,j,l,h in data['cuts']}
    assert len(bounds)==len(data['cuts']) and data['D'] in (6,8)
# The orientation-reversing involution, written explicitly for this mesh.
identity=tuple(range(22))
tau=(13,14,20,19,12,5,6,7,15,21,18,11,4,0,1,8,16,17,10,3,2,9)
assert all(tau[tau[i]]==i for i in identity)
def group_for(g):
    assert all(g[i][j]==g[tau[i]][tau[j]] for i in identity for j in identity)
    if {mesh.move(e,tau) for e in weak}==weak and {mesh.move(e,tau):r for e,r in bounds.items()}==bounds:
        return [identity,tau]
    return [identity]
mesh.group_of=group_for
import state
from state import *
from hinge import E6,key6,minor
from flint import fmpz_mat
import price
from cut import verify as check_cut
assert EXACT and 10<=data['bits']<=50
T=set(active)
state.active=set()
state.triples=[t for t in triples if len(set(choose(t,2))&T)>=2]
G=T-weak
assert len(T)==60 and len(G)==60-len(weak)
box={}
for e in T:
    rims=sum(edge(i,j) in weak for i in e for j in neigh[e])
    assert len(neigh[e])==2 and rims<=1 and not (rims and e in weak)
    box[e]=(l,a) if e in weak else (rim if rims else a,b)
def cut_boxes():
    for e,(L,H) in bounds.items():
        assert e in G and box[e][0]<=Q(L,1000)<Q(H,1000)<=box[e][1]
        box[e]=(Q(L,1000),Q(H,1000))
if not double:cut_boxes()
for e in sorted(set(pairs)-T):
    common=sum(all(edge(i,k) in G for i in e) for k in neigh[e])
    U=[Q(115,1000),Q(435,1000),a][common]
    L=Q(-1)
    for k in range(1,len(neigh[e])+1):
        for P in choose(neigh[e],k):
            tot=sum(box[edge(i,j)][0] for i in e for j in P)
            L=max(L,tot**2/(2*k*(1+(k-1)*b))-1)
    box[e]=L,U
if double:cut_boxes()
assert all(-1<=lo<hi<1 for lo,hi in box.values())
assert all(box[e]==box[rep(e)] for e in pairs)
state.dom=lambda e,flag:box[e]

class Direct(Model):
    def __init__(self):
        super().__init__(data['D'],9 if double else 10)
        for R in self.tri.values():R.face=set(R.E)<=T
        self.factors=iter(data['factors'])
        self.denom=1<<(2*data['bits'])
        self.residual=scale(self.c,self.denom)
        self.todo=set()
        self.blocks=0
    def block(self,n,tag,loc=None):
        assert not self.todo
        self.todo={(i,j)for i in range(n)for j in range(i+1)}
        self.blocks+=1
        Y=next(self.factors)
        if not Y:self.M=None;return
        assert len(Y)==n and len(Y[0])>0 and all(len(r)==len(Y[0]) and all(type(v)is int for v in r)for r in Y)
        F=fmpz_mat(Y)
        self.M=F*F.transpose()
    def row(self,i,j,r):
        self.todo.remove((max(i,j),min(i,j)))
        if self.M is None:return
        m=int(self.M[i,j])
        assert all(type(u) in (Q,int) for u in r.values())
        if m:addto(self.residual,r,-m*(2 if i!=j else 1))
    def angular(self):
        def faces():
            for t,R in self.tri.items():
                if R.face:
                    flags=[i for i,e in enumerate(R.E) if e in weak]
                    assert len(flags)<=1
                    yield t,R.E,tuple(box[e] for e in R.E),[(flags[0] if flags else None,{p:R.link[(0,0,0),p]for p in exps(4)})]
        for q in price.apply(Q,mm,vertices,sorted(weak),rep,group,move,faces()):
            self.block(1,'angle');self.row(0,0,q)
    def patch(self,H):
        E=tuple(edge(H[i],H[j])for i,j in E6)
        one=const(k=6)
        U=[[one]*4 for _ in range(4)]
        for t,(i,j) in enumerate(E6):U[i][j]=U[j][i]=normed(E[t],0,t,6)
        D=minor(U)
        pivot=max((p for p in D if key6(p)[0]==4 and sum(p)==4),key=lambda p:(abs(D[p]),p))
        link={}
        for p in exps(4,6):
            if p==pivot:continue
            n,q,x=key6(p)
            if n==0:v=unit()
            elif n==2:v=self.pair(edge(H[q[0]],H[q[1]]),0,x[0])
            elif n==3 and (sum(x)<=2 or all(A[H[i]][H[j]] for i,j in choose(q,2))):
                t=tuple(sorted(H[i]for i in q))
                R=self.tri[rep(t)]
                relabel=next(g for g in group if move(t,g)==R.t)
                powers={move(e,relabel):k for e,k in zip(E,p)}
                v=R.link[(0,0,0),tuple(powers[e]for e in R.E)]
            else:v=unit(self.new())
            link[p]=v
        def value(poly):
            r={}
            for e,c in poly.items():addto(r,link[e],c)
            return r
        v=D.pop(pivot)
        link[pivot]=scale(value(D),-1/v)
        def gram(d,p):
            self.block(len(exps(d,6)),'patch')
            for i,j,expr in weight(d,6,p):self.row(i,j,value(expr))
        gram(2,one)
        for j in range(6):gram(1,sub(one,square(axis(j,k=6))))
        gram(0,sub(minor(U,(2,),(3,)),const(Q(47,1000),k=6)))
        basis=[one]+[axis(i,k=6) for i in range(6)]
        if E[0] in weak:
            assert all(box[e]==(rim,b) for e in E[1:5])
            for i in range(4):
                t=many(*(minor(U,(i,),(j,)) for j in range(4)))
                t=scale(t,1 if i>=2 else -1)
                for k,s in product(range(6),(-1,1)):gram(0,mm(t,many(one,scale(basis[1+k],s))))
            rim_sum=many(*(U[i][j] for i,j in E6[1:5]))
            gram(1,many(const(Q(513,256),k=6),scale(U[0][1],2),scale(rim_sum,-1)))
            gram(1,many(const(Q(9,32),k=6),scale(U[0][1],Q(15,32)),scale(U[2][3],-1)))
        F=[(e,p) for e in E6 for p in basis]
        self.block(len(F),'compound')
        for i,((i1,i2),p) in enumerate(F):
            for j,((j1,j2),q) in enumerate(F[:i+1]):
                u=sub(mm(U[i1][j1],U[i2][j2]),mm(U[i1][j2],U[i2][j1]))
                self.row(i,j,value(mm(u,mm(p,q))))
        L=[(i,p) for i in range(4) for p in basis]
        for k,s in product(range(6),(-1,1)):
            v=many(one,scale(basis[1+k],s))
            self.block(len(L),'weighted')
            for i,(i1,p) in enumerate(L):
                for j,(j1,q) in enumerate(L[:i+1]):
                    self.row(i,j,value(mul(U[i1][j1],v,p,q)))
    def t(self,i,j,r=1):
        if i==j:return unit()
        e=edge(i,j);u=normed(e,0,0,1)
        return many(*(scale(self.pair(e,0,d),c)for (d,),c in mul(*([u]*r)).items()))
    def frames(self):
        assert group==[identity]
        for v in V:
            def entry(i,j):
                if i==v:return self.t(v,j)
                if j==v:return self.t(v,i)
                if i==j:return self.t(v,i,2)
                if tuple(sorted((v,i,j))) not in self.tri:return unit(self.new())
                R,p,q=self.tripledata(v,i,j)
                z=(0,0,0)
                return R.eval(z,mm(R.norm[z][p],R.norm[z][q]))
            uv={(i,j):entry(i,j)for i in V for j in range(i+1)}
            for q in (0,1):
                I=[i for i in V if not q or i!=v]
                self.block(len(I),'frame')
                for i,u in enumerate(I):
                    for j,w in enumerate(I[:i+1]):
                        a0=uv[u,w]
                        self.row(i,j,sub(self.t(u,w),a0)if q else a0)
    def run(self):
        self.angular()
        self.zonal()
        self.roots()
        self.minors()
        for R in self.tri.values():R.grams()
        for e in orbits:
            if e in T:self.patch((*e,*neigh[e]))
        if double:self.frames()
        assert next(self.factors,None) is None and not self.todo
        assert all(type(v) in (Q,int) for v in self.residual.values())
        floor=(self.residual[-1]-sum(abs(v)for i,v in self.residual.items()if i!=-1))/self.denom
        assert type(floor) is Q
        print(path.name,self.blocks,self.n,floor*10**16//1,flush=True)
        assert floor>Q(18528753615,10**8)
check_cut()
price.validate()
Direct().run()
