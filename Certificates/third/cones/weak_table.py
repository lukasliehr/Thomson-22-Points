"""Rigorous tensor enclosures for weak face angles."""
from angles import B, I, N, U, validate
from fractions import Fraction as Q
import numpy as np
from itertools import product
from flint import fmpq as R, fmpq_mat, arb, ctx
from math import comb,lcm
from functools import lru_cache

dom=[(Q('.334978'),Q('.475')),(Q('.515'),Q('.795')),(Q('.515'),Q('.795'))]
def frac(x):return arb(R(x.numerator,x.denominator))

def budget(edges):
    """Sixth-derivative interpolation loss in 2^-26 units, including rounding."""
    assert all(0<=a<b<=B and b-a<=Q(1,25) for a,b in edges)
    corners=list(product(*edges))
    delta=min(1+2*x*y*z-x*x-y*y-z*z for x,y,z in corners)
    assert delta>0
    M=max(abs(x-y*z) for x,y,z in corners)
    M=max(M,max(abs(y-x*z) for x,y,z in corners),max(abs(z-x*y) for x,y,z in corners))
    r=[Q(5)]
    assert r[0]**2*delta>1
    s=[1/(1-B*B)]
    for j in range(1,6):
        r.append(((2*j-1)*M*r[-1]+(j-1)*(r[-2] if j>1 else 0))/(j*delta))
        s.append((2*B*s[-1]+(s[-2] if j>1 else 0))/(1-B*B))
    t=lambda j: sum(r[i]*s[j-i] for i in range(j+1))
    L=Q(16,5)
    H=Q(7,100)*Q(1,50)**6
    factor=H*(1+L+L*L)
    return 2+math.ceil(U*max(r[5],M*t(5)+B*t(4))*factor/6)

import math
@lru_cache(None)
def tables():
    """Opposite and incident angle arrays, each with a per-cell error bound."""
    validate()
    ctx.prec=120
    E=fmpq_mat([[R(comb(N,p)*i**p*(N-i)**(N-p),N**N) for p in range(N+1)] for i in range(N+1)])
    D=E.inv()
    den=lcm(*(int(v.denominator) for v in D.entries()))
    C=np.array([[int(D[i,j]*den) for j in range(6)] for i in range(6)],dtype=object)
    norm=max(sum(abs(r)) for r in C)
    assert norm>den and norm**3*U<den**3*I
    def scaled(v):
        y=int((v*I+arb(R(1,2))).mid().floor().unique_fmpz())
        assert abs(v*I-y)<1
        return y
    def transform(M):
        for j in range(3):
            a=np.moveaxis(M,j,0)
            a[:]=(C@a.reshape(8,6,-1)).reshape(a.shape)
        v=np.asarray((M*U)//(den**3*I),np.int64)
        assert np.max(abs(v))<=4*U
        return np.ascontiguousarray(v)
    def grid(lo,hi):return [lo+(hi-lo)*Q(i,8) for i in range(9)]
    g=[grid(a,b) for a,b in dom]
    pts=[[frac(p[i]+(p[i+1]-p[i])*Q(j,5)) for i in range(8) for j in range(6)] for p in g]
    sq=[[(1-x*x).sqrt() for x in t] for t in pts]
    y=np.empty((2,48,48,48),dtype=object)
    for i,x in enumerate(pts[0]):
        for j,v in enumerate(pts[1]):
            for k,w in enumerate(pts[2]):
                if j>=k:y[0,i,j,k]=y[0,i,k,j]=scaled(((x-v*w)/(sq[1][j]*sq[2][k])).acos())
                y[1,i,j,k]=scaled(((v-x*w)/(sq[0][i]*sq[2][k])).acos())
    err=np.zeros((48,48,48),np.int64)
    for i,j,k in product(range(8),repeat=3):
        q=budget([p[d:d+2] for p,d in zip(g,(i,j,k))])
        err[6*i:6*i+6,6*j:6*j+6,6*k:6*k+6]=q
    return np.stack([transform(y[0]),transform(y[1])]),err

def fit():
    """Untrusted proposal by cyclic row generation in a small linear program."""
    from scipy.optimize import linprog
    from numpy.polynomial.chebyshev import chebvander
    import theta_support as ts
    import json
    M=ts.matrix();A1=M.astype(float)/ts.den**3
    angles,err=tables()
    print("error",err.min()/U,err.max()/U)
    x=np.arange(-1,1.001,.025)
    def vec(i):
        center,width=(.30,.44) if i==0 else (.22,.40)
        w=np.exp(-((x-center)/width)**2)
        return w@chebvander(x,4)/sum(w)
    obj=-np.array([np.prod([vec(j)[k] for j,k in enumerate(t)]) for t in ts.exps])
    out=[]
    for ix in [0,1]:
        for s in (-1,1):
            b=(s*angles[ix]-err).ravel()/U
            idx=np.arange(0,len(b),31)
            for it in range(15):
                sol=linprog(obj,A_ub=A1[idx],b_ub=b[idx],bounds=(-3,3),method='highs',options={'threads':1})
                assert sol.success
                c=sol.x
                x2=A1@c-b
                if x2.max()<1e-7:break
                idx=np.unique(np.r_[idx,np.argsort(-x2)[:700]])
            if ix==0:
                rev=np.array([ts.exps.index((i,k,j)) for i,j,k in ts.exps])
                c=.5*(c+c[rev])
            c[0]-=max(0,(A1@c-b).max())+1.e-7
            print('price',ix,s,-obj@c,it,flush=True)
            out.append(np.rint(c*ts.scale).astype(int).tolist())
    Path('weak.json').write_text(json.dumps(out))

from pathlib import Path
if __name__=='__main__':fit()
