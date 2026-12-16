"""Small rational check for the omitted-point inequality."""
from pathlib import Path
from fractions import Fraction as Q
from math import comb, factorial, lcm
import sys
import json
import numpy as np
from flint import fmpq, fmpq_mpoly_ctx
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'structure/separation'))
import univariate as un
from kernel import bernmatrix

if not __debug__:
    raise RuntimeError('Enable Python assertions')

def F(v):
    return fmpq(int(v.numerator),int(v.denominator))

ctx=fmpq_mpoly_ctx.get(('R','z','e'))
R,z,e=ctx.gens()

def peval(P,t):
    v=ctx.constant(0)
    for c in P[::-1]:
        v=t*v+F(c)
    return v

def bernstein(P,degrees,bounds,upper=False):
    # Initial product Bernstein coefficients, with one common positive scale.
    scale=lcm(*(int(c.denominator) for c in P.coeffs()))
    T=np.zeros(tuple(n+1 for n in degrees),dtype=object)
    for key,c in P.terms():
        T[tuple(map(int,key))]=int(c*scale)
    for n,(a,b) in zip(degrees,bounds):
        T=np.tensordot(T,np.array(bernmatrix(n,Q(a),Q(b)),dtype=object).T,axes=([0],[0]))
    # Normalize each tensor to 30 bits. Downward for the test, upward for the constraint.
    scale=max(1,int(np.max(abs(T))))
    T=(T*(1<<30)+(scale-1 if upper else 0))//scale
    return T.astype(np.int64)

def split(T,axis):
    W=np.moveaxis(T,axis,0)
    L=np.empty_like(W)
    R=np.empty_like(W)
    for i in range(len(W)):
        L[i],R[-1-i]=W[0],W[-1]
        W=(W[1:]+W[:-1])//2
    return np.moveaxis(L,0,axis),np.moveaxis(R,0,axis)

def prove(P,S,bounds):
    # Prove P >= 0 wherever S >= 0. Keep the two arrays scaled independently.
    degrees=tuple(map(int,P.degrees()))
    assert all(a<=b for a,b in zip(S.degrees(),degrees))
    A=bernstein(P,degrees,bounds)
    B=bernstein(S,degrees,bounds,True)
    def visit(A,B,depth):
        bad=A<0
        if not bad.any() or B.max()<0:
            return 1
        if B[bad].max()<0:
            u=-A[bad]; v=-B[bad]
            i=np.argmax(u/v)
            # Verify the proposed multiplier exactly. All products fit in int64.
            if (A*v[i]>=B*u[i]).all():
                return 1
        assert depth<28,(depth,A.min(),A.max(),B.min(),B.max())
        axis=0 if depth<3 else [0,2,1][depth%3]
        return sum(visit(a,-b,depth+1) for a,b in zip(split(A,axis),split(-B,axis)))
    count=visit(A,B,0)
    print('PASS degrees',degrees,'boxes',count,flush=True)

def read():
    data=json.loads((HERE/'bound.json').read_text())
    def numbers(v):
        if type(v) is list: return [numbers(x) for x in v]
        assert type(v) is int
        return Q(v,10**11)
    return map(numbers,[data[k] for k in ('h','A','near','far','w')])

def univar(poly,a,b):
    assert poly.degrees()[1:]==(0,0)
    v=[Q(0)]*(int(poly.degrees()[0])+1)
    for (i,_,_),c in poly.terms():
        v[int(i)]=Q(int(c.numerator),int(c.denominator))
    ok,n,depth,lo=un.prove_nonneg(v,Q(a),Q(b),True)
    assert ok
    print('PASS univariate',len(v)-1,'pieces',n,'margin',float(lo))

def verify():
    h,A,C,G,W=read()
    assert len(h)==len(W)+1 and A>0 and min(h)>=0
    assert len(C)==len(G)==3 and all(len(w)==3 and all(len(v)==2 for v in w) for w in W)
    assert W[0][2]==[0,0]
    D=len(W)
    leg=un.legendre(D)
    P0=[peval(row,R) for row in leg]
    L=[P0]
    for k in (1,2): L.append([p.derivative(0) for p in L[-1]])
    H=sum(F(c)*p for c,p in zip(h,P0))
    t=1-R**2/2
    univar(F(A)-R*H.compose(t,z,e),'.64',2)
    U=Q('185.28753615')
    base=210*h[0]-Q(21,2)*sum(h[1:])-U*A
    cost=ctx.constant(0)
    for l,row in enumerate(W,1):
        for k,v in enumerate(row):
            if v==[0,0]:continue
            assert h[l]>0
            n=Q(factorial(l+k),(1+(k>0))*factorial(l-k))
            cost+=F(n/(2*h[l]))*peval(v,R)**2*(4*R*(1-R) if k==1 else 1)
    univar(F(base-Q('.18'))+19*peval(C,R)+2*peval(G,R)-cost,0,'.092')
    def harmonics(t,Q0,Q1):
        # Linear weights evaluated at Q1/Q0, with common denominator Q0.
        return [sum((F(v[k][0])*Q0+F(v[k][1])*Q1)*L[k][l].compose(t,z,e) for l,v in enumerate(W,1)) for k in range(3)]
    p=1-e**2
    r,s=R-e*z,R+e*z
    t,v=1-r**2/2,1-s**2/2
    M=(t+v)/2
    def fixed(t,b,r,s0):
        g,j,k=harmonics(t,1,e**2)
        H=p*g+2*e*p*b*j+(2*b**2-p*(1-t*t))*k
        return (r*s0)**3*H+p*(F(A)*r**2-t)*s0**3
    T=r*s
    P=2*p*R*(3*R**2+(e*z)**2)*z**2-2*p*peval(C,e**2)*T**3
    for t,b,r0,s0 in [(t,e*M-p*R*z,r,s),(v,e*M+p*R*z,s,r)]:
        P+=fixed(t,b,r0,s0)
    S=p*(1-R**2*z**2)-M**2
    def halve(P):
        assert all(j%2==k%2==0 for i,j,k in P.monoms())
        return ctx.from_dict({(int(i),int(j)//2,int(k)//2):c for (i,j,k),c in P.terms()})
    prove(halve(P),halve(S),[('.64',2),(0,1),(0,'.092')])
    # Moving labels. Here e=sqrt(q/(1-q)), z is the tangent coordinate.
    t=1-R**2/2
    c=Q('.115')
    assert Q('.18')**2*(2-2*c)**5>Q(9,16)
    d=1+e**2
    g,j,k=harmonics(t,d,e**2)
    H=d*g+2*e*z*j+d*(2*z**2-(1-t*t))*k
    margin=F(G[0])*d**2+F(G[1])*e**2*d+F(G[2])*e**4
    P=d**2*(F(A)*R**2-(1+t)-F(Q('.18'))*R**3)+R**3*(H-margin)
    S=1-t**2-z**2
    assert Q('1.33')**2<=2-2*c and Q('.32')**2>=Q('.092')/Q('.908')
    prove(P,S,[('1.33',2),(-1,1),(0,'.32')])

if __name__=='__main__':verify()
