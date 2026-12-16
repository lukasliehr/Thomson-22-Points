"""Certified chord ranges for the six polynomials in the moving-label tests."""
from fractions import Fraction as Q
import numpy as np
from pathlib import Path
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'structure/separation'))
import univariate as un
def nums(x):
    if type(x)==list:return [nums(v) for v in x]
    assert type(x)==int
    return Q(x,10**12)
def build(name):
    data=json.loads((Path(__file__).resolve().parent/(name+'.json')).read_text())
    h,A,C,W=[nums(data[k]) for k in ('h','A','C','w')]
    R=[0,1];t=[1,0,Q(-1,2)]
    def deriv(P):return [i*x for i,x in enumerate(P)][1:]
    def combination(k,col):
        p=[0]
        for l,v in enumerate(W,1):
            g=leg[l]
            for _ in range(k):g=deriv(g)
            p=un.padd(p,[v[k][col]*w for w in g])
        return un.compose(p,t)
    leg=un.legendre(len(W))
    out=[]
    for col in (0,1):
        a,b,c=[combination(k,col) for k in range(3)]
        f=un.padd(a,un.pmul(c,un.padd(un.pmul(t,t),[-1])))
        f=un.padd(f,[-C[4][col]])
        out.extend([un.padd(un.pmul(f,R),[A*(1-col)]),b,c])
    center=Q(".02" if name=="low" else ".065")
    for i in range(3):out[i]=un.padd(out[i],[center*x for x in out[i+3]])
    def bern(P):
        # Floor the initial coefficients and each midpoint. The upper
        # correction includes one unit for every possible rounding step.
        coeff=un.bernstein(P,Q(1),Q(2))
        assert len(P)<=32
        unit=1<<41
        values=[int((c*unit).__floor__()) for c in coeff]
        assert max(map(abs,values))<2**60
        x=np.array(values,dtype=np.int64)
        T=x[None,:]
        for j in range(14):
            L=np.empty_like(T);H=np.empty_like(T)
            for i in range(T.shape[1]):
                L[:,i]=T[:,0];H[:,-1-i]=T[:,-1]
                T=(T[:,1:]+T[:,:-1])//2
            T=np.stack((L,H),axis=1).reshape(-1,len(x))
        return np.stack((T.min(1)//2**18, -((-T.max(1)-1-14*len(x))//2**18)),axis=1)
    def interval(x):return [int((x*2**23).__floor__()),int((x*2**23).__ceil__())]
    with open(name+'.dat','w') as f:
        print(*interval(C[4][2]),file=f)
        for a,b in zip(C[4],C[5]):print(*interval(a-b),file=f)
        np.savetxt(f,np.hstack([bern(p) for p in out]),fmt='%d')
if __name__=='__main__':
    build('low')
    build('high')
