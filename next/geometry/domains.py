"""Dyadic interpolation tables for angles on a triangle or a split quad."""
from fractions import Fraction as Q
from math import comb,lcm,isqrt
from itertools import product
import numpy as np
from flint import fmpq as R, fmpq_mat, arb, ctx
from table import bernstein,parts
A,B,W,H=map(Q,('.475','.795','.334978','.515'))
U=1<<26
I=1<<60
N=5
def radius(intervals,width):
    delta=min(1+2*x*y*z-x*x-y*y-z*z for x,y,z in product(*intervals))
    assert delta>0
    M=max(max(abs(x-y*z),abs(y-x*z),abs(z-x*y)) for x,y,z in product(*intervals))
    r=[Q(1+isqrt(int(10000/delta)),100)]
    assert r[0]**2*delta>1
    s=[1/(1-B*B)]
    for j in range(1,6):
        r.append(((2*j-1)*M*r[-1]+(j-1)*(r[-2] if j>1 else 0))/(j*delta))
        s.append((2*B*s[-1]+(s[-2] if j>1 else 0))/(1-B*B))
    t=lambda j: sum(r[i]*s[j-i] for i in range(j+1))
    L=Q(16,5)
    factor=Q(7,100)*(width/2)**6*(1+L+L*L)
    return 2+int(max(r[5],M*t(5)+B*t(4))*factor*U/6+1)

def validate():
    # Bound Lagrange amplification and the nodal product on [-1,1].
    grid=[Q(i,N) for i in range(N+1)]
    def nodal(except_i):
        v=[Q(1)]
        for j,s in enumerate(grid):
            if j==except_i:continue
            fact=(grid[except_i]-s) if except_i>=0 else Q(1,2)
            v=[(a-s*b)/fact for a,b in zip([0]+v,v+[0])]
        return parts(bernstein(v,Q(0),Q(1),len(v)-1),9)
    L=Q(16,5)
    assert all(sum(max(map(abs,p)) for p in ps)<=L for ps in zip(*(nodal(i) for i in range(6))))
    assert all(max(map(abs,p))<=Q(7,100) for p in nodal(-1))

    assert radius([(A,B)]*3,(B-A)/8)<=1100
    assert radius([(W,A),(H,B),(H,B)],max((A-W)/6,(B-H)/12))<=1100
    Hn=Q(7,100)*Q(1,50)**6
    assert Q(8,5)**2*(2-2*B)>=1
    assert Hn*Q(8,5)*Q(comb(12,6),4**6)/(1-B)**6 < Q(2,U)
    assert 2*Hn*max(Q(231,16),7*Q(429,16)) < Q(1,U)
def tables():
    validate()
    ctx.prec=120
    E=fmpq_mat([[R(comb(N,p)*i**p*(N-i)**(N-p),N**N) for p in range(N+1)] for i in range(N+1)])
    D=E.inv()
    den=lcm(*(int(v.denominator) for v in D.entries()))
    C=np.array([[int(D[i,j]*den) for j in range(6)] for i in range(6)],dtype=object)
    norm=max(sum(abs(r)) for r in C)
    assert norm>den and norm**3*U<den**3*I
    ans=arb.pi()
    def scaled(v):
        y=int((v*I+arb(R(1,2))).mid().floor().unique_fmpz())
        assert abs(v*I-y)<1
        return y
    pi=scaled(ans)*U//I

    def transform(M,d):
        for j in range(d):
            a=np.moveaxis(M,j,0)
            a[:]=(C@a.reshape(-1,6,int(a.size//a.shape[0]))).reshape(a.shape)
        v=np.asarray((M*U)//(den**d*I),np.int64)
        assert np.max(abs(v))<=4*U
        return np.ascontiguousarray(v)
    def axis(q,r,n):
        return [arb(R(p.numerator,p.denominator)) for i in range(6*n) for p in (q+(r-q)*(5*(i//6)+i%6)/(5*n),)]
    def edge(p):
        z=np.empty((len(p),12),dtype=object)
        for i,x in enumerate(p):
            f=1/(2-2*x).sqrt()
            P=[arb(1),x]
            for j in range(1,7):P.append(((2*j+1)*x*P[-1]-j*P[-2])/(j+1))
            w=(x-arb(R(565,1000)))/arb(R(23,100))
            z[i]=[scaled(v) for v in [f,*[-2*p for p in P[1:]],w,2*w*w-1,w*(4*w*w-3),8*w**4-8*w*w+1]]
        return transform(z,1)
    def ang(u,v,w):
        t=np.empty((len(u),len(v),len(w)),dtype=object)
        S=[(1-x*x).sqrt() for x in v]
        T=[(1-x*x).sqrt() for x in w]
        for j,y in enumerate(v):
            for k,z in enumerate(w):
                if v is w and k>j:continue
                l=1/(S[j]*T[k]);g=y*z
                for i,x in enumerate(u):
                    t[i,j,k]=scaled(((x-g)*l).acos())
                    if v is w:t[i,k,j]=t[i,j,k]
        return transform(t,3)
    def blocks(X):
        a,b,c=X.shape[:3]
        return np.ascontiguousarray(X.reshape(a//6,6,b//6,6,c//6,6,3).transpose(0,2,4,1,3,5,6).reshape(-1,216,3))
    u,v,w=axis(A,B,8),axis(W,A,6),axis(H,B,12)
    full=ang(u,u,u)
    opp=ang(v,w,w)
    rim=ang(w,v,w)
    stk=np.concatenate([blocks(np.stack((full,full.transpose(2,0,1),full.transpose(1,2,0)),3)),
                        blocks(np.stack((opp,rim.transpose(1,0,2),rim.transpose(1,2,0)),3))])
    rng=np.stack((stk.min(1),stk.max(1)),axis=2)
    assert stk.shape==(512+864,216,3)
    return stk,rng,np.concatenate([edge(u),edge(v),edge(w)]),pi

import math,json
def edge_prices(poly):
    values=np.zeros((2001,156),np.int64)
    for i in range(4,9):
        for j in range(i,9):
            idx=1200+10*i+j
            p=list(map(Q,poly['table'][str(idx)]))
            n=len(p)-1
            q=[]
            for l,h,N in ((A,B,8),(W,A,6),(H,B,12)):
                for t in range(N):
                    u=l+(h-l)*t/N;v=u+(h-l)/N
                    m=(u+v)/2
                    c=[sum(p[b]*math.comb(b,k)*m**(b-k) for b in range(k,n+1)) for k in range(n+1)]
                    rad=(v-u)/2
                    err=sum(abs(c[k])*rad**k for k in range(6,n+1))
                    q += [math.floor((x-err)*2**40) for x in bernstein(c[:6],-rad,rad,5)]
            values[idx]=q
    assert np.max(abs(values))<=2**38
    return values
