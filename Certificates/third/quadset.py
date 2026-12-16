"""Untrusted choice of ordered four-label patches."""
from itertools import combinations as choose
import numpy as np
from cases import *
def select(mode):
  allhinges={rep(tuple(sorted((*e,*neigh[e])))):tuple((*e,*neigh[e])) for e in sorted(E0)}
  tabs=list(allhinges.values())
  if not mode:return [tuple((*e,*neigh[e])) for e in sorted(e for e in orbits if e in E0)]
  V0=range(22)
  g=np.array(A)
  D=g.sum(1)
  gh=g/np.sqrt(D[:,None]*D[None,:])
  w,z=np.linalg.eigh(gh)
  P=z[:,-4:-1]/np.sqrt(D[:,None]);P/=np.linalg.norm(P,axis=1)[:,None]
  M=P@P.T
  F=[t for t in choose(V0,3) if all(g[i,j] for i,j in choose(t,2))]
  res={}
  def add(x):
    u=rep(tuple(sorted(x)))
    if u not in allhinges and u not in res:res[u]=tuple(x)
  if mode in ('all','rim','across'):
    for F0 in F:
        for i in V0:
            if i in F0:continue
            val=sum(g[i,j] for j in F0)
            if mode=='all' or mode=='rim' and val>=1 or mode=='across' and val==0:add((*F0,i))
  elif mode.startswith('star'):
    for i in V0:
        for t in choose(np.flatnonzero(g[i]),3):
            add((i,*map(int,t)))
  elif mode.startswith("pan"):
    power=int(mode[3:])
    for F0 in F:
       ds=np.min(M[list(F0)],axis=0)
       for i in np.argsort(ds)[:power]:add((*F0,int(i)))
  elif mode.startswith('spread') or mode.startswith('face') or mode.startswith('pair'):
    # Cover all target nonedges preferentially using well spread patches.
    import math
    n=int(''.join(i for i in mode if i.isdigit()))
    done=set(allhinges)
    cand=[]
    for t in choose(V0,4):
        if t!=rep(t) or t in done:continue
        L=tuple(choose(t,2))
        ti=max(sum(g[i,j] for i,j in choose(S,2)) for S in choose(t,3))
        if mode.startswith('face') and ti<3:continue
        if mode.startswith('pair') and not any(g[i,j] and g[k,l] for (i,j),(k,l) in zip(L,L[::-1])):continue
        q=sum(np.linalg.det(M[np.ix_(v,v)]) for v in choose(t,3))
        keys=sorted(set(rep(e) for e in L if not g[e]))
        cand.append((t,q,keys,L))
    counts={e:0 for e in orbits if e not in E0}
    for l in range(n):
        best=-1
        for t,q,keys,L in cand:
            if t in res:continue
            v=(.5+q)*sum(1/(.4+counts[e])**1.5 for e in keys)
            if v>best:best=v;top=t;zz=keys
        if best<0:break
        add(top)
        for e in zz:counts[e]+=1
  else:raise ValueError(mode)
  return [tuple(map(int,t)) for t in tabs+list(res.values())]
