"""Directed enclosure of linear combinations of spherical angles."""
import numpy as np
from flint import arb,ctx
from check import *
from mesh import V
from math import comb,isqrt
ctx.prec=100
def asarb(q):
    return arb(int(q.numerator))/int(q.denominator)
def deriv(p,i):
    out={}
    for e,v in p.items():
        n=e[i]
        for j in range(n-1,-1,-2):
            u=list(e);u[i]=j
            u=tuple(u)
            out[u]=out.get(u,0)+v*n*(2 if j else 1)
    return out
@lru_cache(None)
def transform(d):
    p=[{(0,):1},{(0,):-1,(1,):2}]
    for _ in range(1,d):
        p.append(sub(add(scale(p[-1],-2),{(j+1,):4*v for (j,),v in p[-1].items()}),p[-2]))
    return [[sum(v*Q(comb(k,j),comb(d,j)) for (j,),v in r.items() if j<=k) for k in range(d+1)] for r in p]
def bern(p,d):
    B=np.zeros((d+1,)*3,dtype=object)
    for e,v in p.items():
        assert all(i<=d for i in e)
        B[e]=v
    T=np.array(transform(d),dtype=object)
    for i in range(3):
        B=np.tensordot(B,T,axes=(0,0))
    return B
def gradpolys(P,coords,w):
    U=[add(constant(m),scale(axis(i),x)) for i,(m,x) in enumerate(coords)]
    D=determinant(U)
    for i in range(3):
        j,k=(i+1)%3,(i+2)%3
        a,b,c=U[i],U[j],U[k]
        g=sub(constant(),square(a))
        # w[i] multiplies the angle opposite product U[i]
        R=add(scale(g,-w[i]),scale(sub(c,times(a,b)),w[j]),scale(sub(b,times(a,c)),w[k]))
        A=times(g,deriv(P,i))
        yield [A,times(A,D),scale(R,coords[i][1])]
    yield [D,scale(determinant([scale(sub(u,constant(h*h)),1/(1-h*h)) for u in U]),Q(1,4))]
@lru_cache(None)
def splitmat(d):
    B=np.zeros((d+1,d+1),dtype=np.int64)
    for i in range(d+1):
        for j in range(i+1):B[i,j]=comb(i,j)*2**(d-i)
    return B.T,B[::-1,::-1].T
def split(v,d):
    return tuple(np.tensordot(v,B,axes=(-3,0))//(1<<d) for B in splitmat(d))
def center(v):
    deg=v.shape[-1]-1
    row=np.array([comb(deg,r) for r in range(deg+1)],dtype=np.int64)
    return int(((v@row)@row)@row)
def measure(P,coords,w,cost,degree=8):
    d=degree+3
    assert 4<=degree<=8
    S=2**28;M=2**12
    polys=list(gradpolys(P,coords,w))
    U=[bern(x,d) for row in polys for x in row]
    def scaled(z):
        v=[int(x*S//1) for x in z.flat]
        assert max(map(abs,v))<8*S
        return np.array(v,dtype=np.int64).reshape(z.shape)
    V=np.array([scaled(z) for z in U])
    G=scaled(bern(P,degree))
    assert np.max(abs(V))<8*S and np.max(abs(G))<8*S
    wt=list(map(asarb,w))
    target=asarb(cost)
    count=0;deep=0
    def go(V,G,D,t):
        nonlocal count,deep
        count+=1; deep=max(deep,t)
        # Exact dyadic domain and integer Bernstein ranges.
        bounds=[(m+r*x,m+r*y) for (m,r),(x,y) in zip(coords,D)]
        if sum(y<a for x,y in bounds)>1:return
        if any(y<a for x,y in bounds) and sum(y<rim for x,y in bounds)>1:return
        if int(V[10].max())+t+1<0:return
        if t>=7:
            er=t+1
            L=isqrt(max(0,(int(V[9].min())*M*M)//S))
            H=isqrt(max(0,((int(V[9].max())+er)*M*M)//S))+1
            if L>0:
                assert H<2*M and L<=H
                Z=L+H
                loss=0
                for i in range(3):
                    # scale S*4*M*M
                    A,AD,B=V[i*3:i*3+3]
                    residual=A*(Z*Z)+AD*(4*M*M)-B*(4*Z*M)
                    err=er*(Z*Z+4*M*M+4*Z*M)
                    err+=(int(np.max(abs(A)))+er)*(H-L)**2
                    lim=int(np.max(abs(residual)))+err
                    loss+=Q(lim,4*Z*L*S)*(D[i][1]-D[i][0])/2/(1-bounds[i][1]**2)
                u,v,z=map(lambda pair:asarb(sum(pair)/2),bounds)
                det=1+2*u*v*z-u*u-v*v-z*z
                Y=(u,v,z)
                theta=sum(wt[i]*((Y[i]-Y[i-1]*Y[i-2])/((1-Y[i-1]**2)*(1-Y[i-2]**2)).sqrt()).acos() for i in range(3))
                lower=asarb(Q(center(G),S*2**(3*degree)))-theta
                if lower+target>asarb(loss):return
                if lower+target<-asarb(Q(2*er,S)):raise ValueError((D,lower,target))
        assert t<42,(D,bounds,lower,target,asarb(loss),count,deep,det)
        i=t%3
        x,y=D[i];m=(x+y)/2
        for k,(g,q) in enumerate(zip(split(V,d),split(G,degree))):
            nd=D.copy();nd[i]=(m,y) if k else (x,m)
            go(g,q,nd,t+1)
    go(V,G,[(Q(-1),Q(1))]*3,0)
    return count,deep

def charge(M,bank):
    # The table stores integer prices and Chebyshev coefficients at scale 2^42.
    import check as context
    prices,polys,costs=bank
    assert M.D<=8
    eta={i:Q(prices[str(i)],2**42) for i in context.vertices}
    for t in M.split:
        w=[eta[context.rep((i,))[0]] for i in t[::-1]]
        P=dict(zip(exponents(M.D),[Q(x,2**42) for x in polys[str(t)]],strict=True))
        E,U,link=M.triples[t]
        c=[M.coords[context.rep(e)] for e in E]
        budget=Q(costs[str(t)],10**9)
        assert budget>0
        nodes,deep=measure(P,c,w,budget,M.D)
        print("angle bound",t,"nodes",nodes,"depth",deep)
        mult=len({context.move(t,p) for p in context.group})
        for r,v in P.items():
            addto(M.residual,link[r],-M.unit*mult*v)
        M.residual[-1]-=M.unit*mult*budget
    m=sum(eta[context.rep((i,))[0]] for i in V)
    pi=Q(314159265358979323846,10**20) if m>=0 else Q(314159265358979323847,10**20)
    if m:assert asarb(2*pi*m)<=2*arb.pi()*asarb(m)
    M.residual[-1]+=M.unit*2*pi*m
