from state import *
import numpy as np
from numpy.polynomial.chebyshev import chebvander,chebval3d
from cases import dom0
@lru_cache(None)
def fit(d,lohi):
    P=2*d+2
    z=np.cos((np.arange(P)+.5)*np.pi/P)
    a=chebvander(z,d).T/P;a[1:]*=2
    U=[(l+h)/2+(h-l)/2*z for l,h in lohi]
    u,v,w=np.meshgrid(*U,indexing="ij")
    D=1+2*u*v*w-u*u-v*v-w*w
    angle=np.arctan2(np.sqrt(np.maximum(D,0)),w-u*v)
    r=np.einsum("ai,bj,ck,ijk->abc",a,a,a,angle,optimize=True)
    return {e:r[e] for e in exps(d)}
def avg(M,i):
    out={}
    for j,k in choose([q for q in V if A[i][q]],2):
        if not A[j][k]:continue
        T,hx,hy=M.tripledata(i,j,k);hz=3-hx-hy
        for st in T.states:
            P=fit(M.D,tuple(dom0(T.E[lx],st[lx]) for lx in (hx,hy,hz)))
            Q={}
            for e,v in P.items():
                key=[0,0,0]
                key[hx],key[hy],key[hz]=e
                Q[tuple(key)]=v
            addto(out,T.eval(st,Q))
    return out
def impose(M):
    for i in vertices:
        r=avg(M,i)
        for sign in (-1,1):
            M.block(1,("angle",i,sign))
            M.row(0,0,many(scale(r,sign),unit(c=float(os.getenv('EPS','1e-5'))-2*math.pi*sign)))
