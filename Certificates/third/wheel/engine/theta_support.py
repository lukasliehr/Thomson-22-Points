"""One-sided polynomial minorants for a face angle of either sign."""
from fractions import Fraction as Q
import numpy as np
from itertools import product


from angles import tables,U
from table import bernstein
exps=[x for x in product(range(5),repeat=3) if sum(x)<=4]
higher=exps+[x for x in product(range(6),repeat=3) if 4<sum(x)<=6]
def exponents(n):
    assert n in (len(exps),len(higher))
    return exps if n==len(exps) else higher
den=320
scale=1<<30
def matrix(basis=exps):
    polys=[[1],[0,1],[-1,0,2],[0,-3,0,4],[1,0,-8,0,8],[0,5,0,-20,0,16]]
    rows=[]
    for p in polys:
        v=[den*x for a in range(-4,4) for x in bernstein(p,Q(a,4),Q(a+1,4),5)]
        assert all(w.denominator==1 and abs(w)<=2*den for w in v)
        rows.append(np.array([int(w) for w in v],np.int64))
    return np.array([(rows[i][:,None,None]*rows[j][None,:,None]*rows[k][None,None,:]).ravel() for i,j,k in basis]).T.copy()
def verify(polys):
    target=tables()[0].ravel()
    matrices={}
    assert abs(target).max() < (1<<28)
    for tag,c0 in polys.items():
        s=1 if int(tag)%2 else -1
        n=len(c0)
        if n not in matrices:matrices[n]=matrix(exponents(n))
        M=matrices[n]
        assert all(type(v)==int for v in c0)
        assert sum(abs(v) for v in c0)*(2*den)**3<1<<63
        assert np.all(M@np.array(c0,np.int64) <= (s*target-338)*(scale//U)*den**3)
    return polys
