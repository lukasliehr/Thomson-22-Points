"""Numerical, one-sided polynomial supports on the four face states."""
from itertools import product
import numpy as np
from scipy.optimize import linprog
from numpy.polynomial.chebyshev import chebvander
from pathlib import Path
import json
E=sorted((e for e in product(range(5),repeat=3) if sum(e)<=4),key=lambda e:(sum(e),e))
lo=.334978;hi=.795
def powers(T):
    y=chebvander((2*T-lo-hi)/(hi-lo),4)
    return np.prod(np.array([y[:,j,[e[j] for e in E]] for j in range(3)]),0)
def solve(A,y,obj):
    indices=np.arange(0,len(y),11)
    for it in range(14):
        sol=linprog(-obj,A_ub=A[indices],b_ub=y[indices],bounds=[(-20,20)]*35,method='highs',options={'threads':1})
        r=A@sol.x-y
        if r.max()<=1.e-7:break
        indices=np.unique(np.r_[indices,np.argsort(-r)[:220]])
    x=sol.x.copy();x[0]-=max(0,r.max())+1.e-5
    return np.rint(x*(1<<29)).astype(int).tolist()
result={}
for s in (0,1):
    bounds=np.array([(.475,hi)]*3 if not s else [(lo,.475),(.515,hi),(.515,hi)])
    T=np.array(list(product(*(np.linspace(l,r,16) for l,r in bounds))))
    x,y,z=T.T
    D=np.sqrt(1+2*x*y*z-x*x-y*y-z*z)
    G=np.arccos((x-y*z)/np.sqrt((1-y*y)*(1-z*z)))
    H=np.arccos((y-x*z)/np.sqrt((1-x*x)*(1-z*z)))
    M=powers(T)
    cen=[.455,.68,.68] if s else [.657]*3
    scale=[.049,.06,.06] if s else [.065]*3
    w=np.exp(-np.sum(((T-cen)/scale)**2,axis=1)*.5)
    obj=(w/w.sum())@M
    for name,val in [('d',D),('a',G),('b',H)]:
        if name=='b' and not s: continue
        for sign in ([1] if name=='d' else [1,-1]):
            r=solve(M,sign*val,obj)
            result[f'{s}{name}{sign}']=r
            print(s,name,sign, (w/w.sum())@(sign*val-M@r/(1<<29)),flush=True)
Path('supports.json').write_text(json.dumps(result))
