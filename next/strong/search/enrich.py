"""Fit additional one-sided angle minorants at a numerical trial embedding."""
import json
import sys
from pathlib import Path
from itertools import permutations
import numpy as np
from numpy.polynomial.chebyshev import chebvander
from scipy.optimize import linprog
import theta_support as ts
from warm import embedding
import support
from config import group,A

name=sys.argv[1]
basis=ts.higher if int(sys.argv[2])>=6 else ts.exps
initial=support.prices()
width=2*len(support.vertices)
out={str(j):initial[str(j)] for j in range(100,100+width)}
target=ts.tables()[0].ravel()
M=ts.matrix(basis).astype(float)/ts.den**3
G=embedding()
T=chebvander((G-.635)/.16,5)
ex=np.array(basis)
g=np.arange(.51,.791,.01)
weights=np.exp(-((g-.68)/.085)**2)
m=weights@chebvander((g-.635)/.16,5)/weights.sum()
nominal=np.prod(m[ex],axis=1)
for p,i in enumerate(support.vertices):
    orb=sorted({u[i] for u in group})
    rows=[]
    for a in orb:
        neighbors=[j for j in range(22) if (A[a]>>j)&1]
        for j,k in permutations(neighbors,2):
            if (A[j]>>k)&1:
                rows.append(T[j,k,ex[:,0]]*T[a,k,ex[:,1]]*T[a,j,ex[:,2]])
    goal=-.80*np.mean(rows,0)-.20*nominal
    for bit,s in enumerate((-1,1)):
        prior=initial[str(100+2*p+bit)]
        prior=np.r_[np.array(prior)/ts.scale,np.zeros(len(basis)-len(prior))]
        b=(s*target-338)/ts.U
        idx=np.arange(0,len(b),63)
        for it in range(10):
            res=linprog(goal,A_ub=M[idx],b_ub=b[idx],bounds=[(q-.015,q+.015) for q in prior],method='highs',options={'threads':1})
            if not res.success:raise RuntimeError(res.message)
            c=res.x
            x=M@c-b
            if x.max()<1.e-7:break
            idx=np.unique(np.r_[idx,np.argsort(-x)[:560]])
        rev=np.array([basis.index((i,k,j)) for i,j,k in basis])
        c=.5*(c+c[rev]); c[0]-=max(0,(M@c-b).max())+1.e-7
        out[str(100+width+2*p+bit)]=np.rint(c*ts.scale).astype(int).tolist()
    print('Finished extra angle supports for orbit',p,flush=True)
ts.verify(out)
Path(name+'.bundle').write_text(json.dumps(out))
