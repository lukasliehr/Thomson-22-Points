"""State model for labelled triangular completions. Shared numeric / rational builder."""
import sys,itertools,json,math,os,time
from collections import Counter,defaultdict
from functools import lru_cache,reduce
from pathlib import Path
from itertools import combinations as choose,product
if not __debug__: raise RuntimeError("Enable assertions")
EXACT="--check" in sys.argv
if EXACT:
    from gmpy2 import mpq as Q
else:
    def Q(n,d=1):return n/d
from mesh import setup,V,pairs,edge,eligible,selected
PROFILE=os.getenv("PROFILE","full")
N=22
ROW=int(os.environ['ROW'])
A,group=setup(ROW)
deg=[sum(a) for a in A]
neigh={e:[k for k in V if A[e[0]][k] and A[e[1]][k]] for e in pairs}
active={e for e in pairs if A[e[0]][e[1]]}
def move(t,g):return tuple(sorted(g[i] for i in t))
@lru_cache(None)
def rep(t):return min(move(t,g) for g in group)
pair_mult=Counter(rep(e) for e in pairs)
orbits=sorted(pair_mult)
triples=sorted(set(rep(t) for t in choose(V,3)))
vertices=sorted(set(min(g[i] for g in group) for i in V))
a,b,l,h=Q(475,1000),Q(795,1000),Q(334978,1000000),Q(817,1000)
rim=Q(515,1000)
def both(e):return [0,1] if e in active else [0]
def dom(e,s):
    if e in active:
        return (l,a) if s else (a,b)
    C=neigh[e]
    if not C:return -1,Q(115,1000)
    lo=-1
    for v in C:
        z=2*l if deg[v]>=6 else l+a
        lo=max(lo,z*z/2-1)
    if any(A[i][j] for i,j in choose(C,2)):
        lo=max(lo,(l+rim)**2/(1+b)-1)
    return lo,Q(435,1000) if len(C)==1 else a
# A scalar affine expression uses key -1 for its constant.
def many(*lst):
    r={}
    for s in lst:
        for i,v in s.items():r[i]=r.get(i,0)+v
    return {i:v for i,v in r.items() if v}
def scale(p,c):return {i:v*c for i,v in p.items() if v*c}
def sub(p,q):return many(p,scale(q,-1))
def unit(j=-1,c=1):return {j:c}
def addto(d,p,c=1):
    for i,x in p.items():d[i]=d.get(i,0)+c*x
def exps(d,k=3):
    return sorted((e for e in product(range(d+1),repeat=k) if sum(e)<=d),key=lambda e:(sum(e),e))
@lru_cache(None)
def prodterms(a,b):
    return tuple(product(*[(abs(x-y),x+y) if x*y else (x+y,) for x,y in zip(a,b)]))
def mm(a,b):
    d={}
    for i,x in a.items():
        for j,y in b.items():
            terms=prodterms(i,j)
            c=x*y*Q(1,len(terms))
            for z in terms:d[z]=d.get(z,0)+c
    return {i:v for i,v in d.items() if v}
def mul(*p):return reduce(mm,p)
def square(p):return mm(p,p)
def const(c=1,k=3):return unit((0,)*k,c)
def axis(i,k=3):return unit(tuple(int(j==i) for j in range(k)))
def normed(e,s,i,k=3):
    low,high=dom(e,s)
    return many(const((high+low)*Q(1,2),k),scale(axis(i,k),(high-low)*Q(1,2)))
def det(u,v,w):return sub(many(const(),scale(mul(u,v,w),2)),many(square(u),square(v),square(w)))
@lru_cache(None)
def gram(n,k,p0):
    p=dict(p0);E=exps(n,k)
    return [(i,j,mm(mm(unit(x),unit(y)),p)) for i,x in enumerate(E) for j,y in enumerate(E[:i+1])]
def weight(n,k,p):
    return gram(n,k,tuple(sorted(p.items())))
@lru_cache(None)
def lower(lo,hi,M):
    # For |x|<=1, sum the binomial series in x to odd order.
    # The discarded Chebyshev terms are charged at cost 1 each.
    L=99
    if EXACT:
        y=1/(2-lo-hi)
        floor=math.isqrt(int(y*10**38))
        c=Q(floor,10**19)
    else:c=(2-lo-hi)**(-.5)
    ratio=(hi-lo)/(2-lo-hi)
    t=[0]*(M+1)
    for n in range(L+1):
        for j in range(n%2,n+1,2):
            v=c*math.comb(n,(n-j)//2)*Q(1 if j==0 else 2,2**n)
            if j<=M:t[j]+=v
            else:t[0]-=v
        c*=ratio*Q(2*n+1,2*n+2)
    return t
def edgekey(e):return tuple(e)
class Triple:
    def __init__(self,B,t):
        self.B=B;self.t=t
        E=self.E=list(choose(t,2))
        I=self.I=[i for i,e in enumerate(E) if e in active]
        self.face=len(I)==3
        self.joint=False
        if len(I)==2:
            center=next(iter(set(E[I[0]])&set(E[I[1]])))
            self.joint=deg[center]>=6
        states=self.states=[s for s in product(*(both(e) for e in E)) if sum(s)<=1+int(self.joint)]
        W=[B.pair(e,1,0) for i,e in enumerate(E) if i in I]
        link=self.link={}
        if self.joint:
            bothmass=unit(B.new())
            self.mass2=bothmass
        for s in states:
            if sum(s)==0:
                x=sub(unit(),many(*W))
                if self.joint:x=many(x,bothmass)
            elif sum(s)==1:
                x=B.pair(E[s.index(1)],1,0)
                if self.joint:x=sub(x,bothmass)
            else:x=bothmass
            link[s,(0,0,0)]=x
        for i,e in enumerate(E):
            for flag in both(e):
                subs=[s for s in states if s[i]==flag]
                assert subs
                for d in range(1,B.D+1):
                    exp=tuple(d if j==i else 0 for j in range(3))
                    x=B.pair(e,flag,d)
                    for s in subs[1:]:
                        k=unit(B.new());link[s,exp]=k
                        x=sub(x,k)
                    link[subs[0],exp]=x
        for s in states:
            for exp in B.mixed:link[s,exp]=unit(B.new())
        self.norm={s:[normed(e,f,i) for i,(e,f) in enumerate(zip(E,s))] for s in states}
        self.kernel={}
        for s in states:
            for i,j in itertools.permutations(range(3),2):
                k=3-i-j
                u,v,w=(self.norm[s][z] for z in (i,j,k))
                F=[const(),sub(w,mm(u,v))]
                G=mm(sub(const(),square(u)),sub(const(),square(v)))
                for q in range(2,B.d+1):F.append(sub(scale(mm(F[1],F[-1]),2),mm(G,F[-2])))
                self.kernel[s,i,j]=F
    def eval(self,s,p):
        a={}
        for e,v in p.items():addto(a,self.link[s,e],v)
        return a
    def grams(self):
        B=self.B;d=B.d
        for s in self.states:
            U=self.norm[s]
            ls=[('one',d,const()),('det',d-2,det(*U))]
            for i,e in enumerate(self.E):
                x=axis(i)
                ls.extend([(f'lo{i}',d-1,many(const(),x)),(f'hi{i}',d-1,sub(const(),x))])
                if self.face and sum(s) and not s[i]:
                    ls.append((f'rim{i}',d-1,scale(sub(U[i],const(rim)),4)))
                if len(self.I)==2 and i not in self.I and sum(s):
                    upper=Q(115 if len(neigh[e])==1 else 435,1000)
                    ls.append((f'lost{i}',d-1,sub(const(upper),U[i])))
            if self.face:
                W=[scale(sub(p,const(h*h)),1/(1-h*h)) for p in U]
                ls.append(('height',d-2,det(*W)))
            for key,order,p in ls:
                if order<0:continue
                B.block(len(exps(order)),('tr',self.t,s,key),('local',self.t))
                for i,j,expr in weight(order,3,p):
                    B.row(i,j,self.eval(s,expr))
class Model:
    def __init__(self,D,L=10,cap=100,skip=0):
        self.D=D;self.d=D//2;self.L=L;self.cap=cap;self.skip=skip
        self.mixed=[e for e in exps(D) if sum(x>0 for x in e)>1]
        self.n=0;self.O={};self.F={}
        self.c={}
        for e in orbits:
            if e in active:self.O[e]=self.new()
            for s in both(e):
                for i in range(1,2*L):self.F[e,s,i]=self.new()
                for i,cf in enumerate(lower(*dom(e,s),2*L-1)):
                    addto(self.c,self.pair(e,s,i),cf*pair_mult[e])
        self.tri={t:Triple(self,t) for t in triples}
        self.entry=[];self.blocks=[];self.localinfo={}
    def new(self):
        self.n+=1;return self.n-1
    def pair(self,e,s,i):
        e=rep(e)
        if i:return unit(self.F[e,s,i])
        if e not in active:return unit()
        j=self.O[e]
        return unit(j) if s else {-1:1,j:-1}
    def block(self,n,tag,loc=None):
        self.bsize=n
        self.loc=loc
        self.off=len(self.entry)
        self.blocks.append((n,self.off,tag,loc))
        self.entry.extend([None]*(n*(n+1)//2))
    def row(self,i,j,v):
        if j>i:i,j=j,i
        self.entry[self.off+i*(i+1)//2+j]=v
    def simple(self):
        W={j:pair_mult[e] for e,j in self.O.items()}
        for s,bound in [(1,1),(-1,6)]:
            self.block(1,('count',s))
            self.row(0,0,scale(sub(W,unit(c=bound)),s))
        for i in vertices:
            J=[j for j in V if A[i][j]]
            W=many(*(self.pair(edge(i,j),1,0) for j in J))
            self.block(1,('vertex',i));self.row(0,0,sub(unit(c=deg[i]-4),W))
            if deg[i]==6:
                m=[]
                for j in J:
                    a=[]
                    for k in J:
                        if k==j:continue
                        T=self.tri[rep(tuple(sorted((i,j,k))))]
                        if T.joint:a.append(T.mass2)
                    m.extend(a)
                    self.block(1,('couple',i,j));self.row(0,0,sub(self.pair(edge(i,j),1,0),many(*a)))
                self.block(1,('none',i));self.row(0,0,many(sub(unit(),W),scale(many(*m),Q(1,2))))
    def minors(self):
        for e in orbits:
            if os.environ.get("GATES")=="1" and e not in self.O and not A[e[0]][e[1]]:
                import gate
                mom=[self.pair(e,0,j) for j in range(6)]
                mass={k:unit(j) for k,j in self.O.items()}
                for q,v in enumerate(gate.blocks(e,A,neigh,rep,mass,mom,lambda:unit(self.new()),dom(e,0),Q)):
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
    def zonal(self):
        polys={}
        for e in orbits:
            for s in both(e):
                t=normed(e,s,0,1)
                P=[const(k=1),t]
                for n in range(1,self.L):
                    P.append(scale(sub(scale(mm(t,P[-1]),2*n+1),scale(P[-2],n)),Q(1,n+1)))
                polys[e,s]=P
        for n in range(1,self.L+1):
            self.block(N,('zonal',n))
            for i in V:self.row(i,i,unit())
            for i,j in pairs:
                e=rep((i,j));r={}
                for s in both(e):
                    for (z,),v in polys[e,s][n].items():addto(r,self.pair(e,s,z),v)
                self.row(i,j,r)
    @lru_cache(None)
    def tripledata(self,i,j,k):
        t=tuple(sorted((i,j,k)))
        r=rep(t)
        g=next(p for p in group if move(t,p)==r)
        T=self.tri[r]
        return T,T.E.index(edge(g[i],g[j])),T.E.index(edge(g[i],g[k]))
    def roots(self):
        for i in selected(vertices,A,PROFILE):
            for k in range(self.d+1):
                M=self.d-k
                F=[]
                if k==0:F.append((None,0,0))
                for j in V:
                    if i==j:continue
                    e=edge(i,j)
                    for s in both(e):
                        cap=min(M,self.cap if s else M)
                        if self.skip and e not in active:cap=min(cap,self.skip)
                        for d in range(int(k==0 and s==0),cap+1):
                            if eligible(PROFILE,i,j,k,d,A,neigh):F.append((j,s,d))
                self.block(len(F),('root',i,k))
                for x,(j,a,p) in enumerate(F):
                    for y,(z,b_,q) in enumerate(F[:x+1]):
                        if j is None:r=unit()
                        elif z is None:r=self.pair(edge(i,j),a,p)
                        elif j==z:
                            r={}
                            if a==b_:
                                e=edge(i,j);u=normed(e,a,0,1)
                                poly=mul(unit((p,)),unit((q,)),*([sub(const(k=1),square(u))]*k))
                                for (d,),v in poly.items():addto(r,self.pair(e,a,d),v)
                        else:
                            r={}
                            T,hx,hy=self.tripledata(i,j,z)
                            exp=[0]*3;exp[hx]=p;exp[hy]=q
                            for s in T.states:
                                if s[hx]!=a or s[hy]!=b_:continue
                                addto(r,T.eval(s,mm(unit(tuple(exp)),T.kernel[s,hx,hy][k])))
                        self.row(x,y,r)
    def build(self):
        self.simple();self.zonal();self.roots();self.minors()
        for T in self.tri.values():T.grams()
    def numerical(self):
        import numpy as np
        import scipy.sparse as sp
        from types import SimpleNamespace
        p=SimpleNamespace(n=self.n,nu=sum(x[0] for x in self.blocks),by=defaultdict(list),groups=defaultdict(list))
        off=0
        globals=[];local={}
        for n,off,tag,loc in self.blocks:
            p.groups[n].append(off)
            if loc is None:globals.extend(range(off,off+n*(n+1)//2))
            else:
                p.by[loc].append(dict(n=n,off=off))
                local[loc]=(local.get(loc,(off,None))[0],off+n*(n+1)//2)
        for n,L in p.groups.items():p.groups[n]=np.array(L)[:,None]+np.arange(n*(n+1)//2)
        p.c=np.array([self.c.get(i,0.) for i in range(self.n)]);p.f0=self.c.get(-1,0.)
        rows=[];cols=[];vals=[];p.b=np.zeros(len(self.entry))
        diag=set()
        for n,L in p.groups.items():diag.update(L[:,np.arange(n)*(np.arange(n)+3)//2].ravel())
        for i,r in enumerate(self.entry):
            if r is None:continue
            s=1 if i in diag else math.sqrt(2.)
            for j,v in r.items():
                if j<0:p.b[i]=s*v
                elif abs(v)>1e-14:rows.append(i);cols.append(j);vals.append(s*v)
        p.A=sp.coo_matrix((vals,(rows,cols)),shape=(len(p.b),p.n)).tocsr()
        p.core=np.unique(p.A[globals].indices);p.coreid=np.full(self.n,-1,dtype=int);p.coreid[p.core]=np.arange(len(p.core))
        p.local=[]
        for loc,(a,z) in local.items():
            r=np.setdiff1d(np.unique(p.A[a:z].indices),p.core)
            p.local.append((*loc,r))
        return p
