"""Rigorous degree-five tensor enclosures for face angles and contact prices."""
from fractions import Fraction as Q
from math import comb,lcm
from itertools import product
import numpy as np
from flint import fmpq as R, fmpq_mat, arb, ctx
from table import bernstein,parts

N=5
A,B=Q(19,40),Q(159,200)
U=1<<26
I=1<<60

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
    # Bound sixth derivatives divided by 6! by majorizing Taylor coefficients.
    delta=min(1+2*x*y*z-x*x-y*y-z*z for x,y,z in product((A,B),repeat=3))
    assert delta>0
    M=max(abs(x-y*z) for x,y,z in product((A,B),repeat=3))
    r=[Q(31,10)]
    assert r[0]**2*delta>1
    s=[1/(1-B*B)]
    for j in range(1,6):
        r.append(((2*j-1)*M*r[-1]+(j-1)*(r[-2] if j>1 else 0))/(j*delta))
        s.append((2*B*s[-1]+(s[-2] if j>1 else 0))/(1-B*B))
    t=lambda j: sum(r[i]*s[j-i] for i in range(j+1))
    H=Q(7,100)*Q(1,50)**6
    factor=H*(1+L+L*L)
    assert max(r[5],M*t(5)+B*t(4))*factor/6 < Q(1,200000)
    assert Q(8,5)**2*(2-2*B)>=1
    assert H*Q(8,5)*Q(comb(12,6),4**6)/(1-B)**6 < Q(2,U)
    # P6 and P7 are the only orders here of degree >5.
    assert H*max(Q(231,16),7*Q(429,16)) < Q(1,U)
    assert Q(1,200000)*U<336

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
    n=48
    pts=[arb(R(475+8*(5*(i//6)+i%6),1000)) for i in range(n)]
    sq=[(1-x*x).sqrt() for x in pts]
    y=np.empty((n,n,n),dtype=object)
    z=np.empty((n,11),dtype=object)
    for i,x in enumerate(pts):
        for j,v in enumerate(pts):
            for k in range(j+1):
                y[i,j,k]=y[i,k,j]=scaled(((x-v*pts[k])/(sq[j]*sq[k])).acos())
        f=1/(2-2*x).sqrt()
        P=[arb(1),x]
        for j in range(1,7):P.append(((2*j+1)*x*P[-1]-j*P[-2])/(j+1))
        w=(x-arb(R(127,200)))/arb(R(4,25))
        z[i]=[scaled(v) for v in [f,*[-2*p for p in P[1:]],w,2*w*w-1,w*(4*w*w-3)]]
    def transform(M,d):
        for j in range(d):
            a=np.moveaxis(M,j,0)
            a[:]=(C@a.reshape(8,6,-1)).reshape(a.shape)
        v=np.asarray((M*U)//(den**d*I),np.int64)
        assert np.max(abs(v))<=4*U
        return np.ascontiguousarray(v)
    # Rows are rounded down from an interpolation within 1/U in every coefficient.
    theta=transform(y,3)
    pair=transform(z,1)
    return theta,pair,pi
if __name__=='__main__':
    a,b,p=tables()
    print(a.shape,b.shape,p,a.min(),a.max(),b.min(),b.max())
