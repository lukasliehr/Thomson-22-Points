"""Fixed-label polynomial and harmonic budget tests."""
from pathlib import Path
from math import factorial
from fractions import Fraction as Q
import numpy as np
import json
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from check import F, ctx, R, z, e, un, peval, bernstein, split, univar
from tables import nums

def proveall(P,constraints,bounds):
    degrees=tuple(map(int,P.degrees()))
    assert all(all(a<=b for a,b in zip(S.degrees(),degrees)) for S in constraints)
    A=bernstein(P,degrees,bounds)
    B=[bernstein(S,degrees,bounds,True) for S in constraints]
    def visit(A,B,depth):
        bad=A<0
        if not bad.any():return 1
        for b in B:
            if b.max()<0:return 1
            if b[bad].max()<0:
                u=-A[bad]; v=-b[bad]
                i=np.argmax(u/v)
                if (A*v[i]>=b*u[i]).all():return 1
        if depth>=56: raise ValueError((A.min(),A.max(),[b.min() for b in B],[b.max() for b in B]))
        axis=0 if depth<3 else [0,2,1][depth%3]
        L,H=split(A,axis)
        T=[split(-b,axis) for b in B]
        return visit(L,[-a for a,b in T],depth+1)+visit(H,[-b for a,b in T],depth+1)
    print('PASS degrees',degrees,'boxes',visit(A,B,0),flush=True)

def verify(name):
    data=json.loads((HERE/(name+'.json')).read_text())
    h,A,C,W=[nums(data[k]) for k in ('h','A','C','w')]
    if name=='low':
        counts=[0,0,0,18,2,1];band=('0','.04')
    else:
        assert name=='high'
        counts=[12,4,1,1,2,1];band=('.04','.09181')
    assert len(h)==len(W)+1 and A>0 and min(h)>=0 and len(C)==6
    assert all(len(c)==3 for c in C) and all(len(w)==3 and all(len(v)==2 for v in w) for w in W)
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
    univar(F(base-Q('.02'))+sum(n*peval(c,R) for n,c in zip(counts,C))-cost,*band)
    # Weights are linear in the squared half-chord q.
    def harmonics(t,Q0,Q1):
        return [sum((F(v[k][0])*Q0+F(v[k][1])*Q1)*L[k][l].compose(t,z,e) for l,v in enumerate(W,1)) for k in range(3)]
    # Here e is delta. Expanding R +/- e*z leaves even powers of both.
    p=1-e**2
    r,s=R-e*z,R+e*z
    t,v=1-r**2/2,1-s**2/2
    M=(t+v)/2
    def fixed(t,b,r,s0):
        g,j,k=harmonics(t,1,e**2)
        H=p*g+2*e*p*b*j+(2*b**2-p*(1-t*t))*k
        return (r*s0)**3*H+p*(F(A)*r**2-t)*s0**3
    T=r*s
    P=2*p*R*(3*R**2+(e*z)**2)*z**2
    for t,b,r0,s0 in [(t,e*M-p*R*z,r,s),(v,e*M+p*R*z,s,r)]:
        P+=fixed(t,b,r0,s0)
    S=p*(1-R**2*z**2)-M**2
    def halve(P):
        assert all(j%2==k%2==0 for i,j,k in P.monoms())
        return ctx.from_dict({(int(i),int(j)//2,int(k)//2):c for (i,j,k),c in P.terms()})
    assert Q('1.02469')**2<=Q('1.05')<=Q('1.02470')**2
    assert Q('1.15328')**2>=2-2*Q('.334978')
    for i,(l,h) in enumerate([('1.02469',2),('.64','1.02470'),('.64','1.15328'),('.64',2)]):
        if not counts[i]:continue
        constraints=[halve(S),(R-F(Q(l)))**2-z*e,(F(Q(h))-R)**2-z*e]
        print('fixed',i,flush=True)
        for a,b in ([(l,"1.7"),("1.7",h)] if h==2 else [(l,h)]):
            proveall(halve(P-2*p*peval(C[i],e**2)*T**3),constraints,[(a,b),(0,1),band])
if __name__=='__main__':
    for name in ('low','high'):verify(name)
