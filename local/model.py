"""Coordinates in reference order, after an orthogonal change of axes.
Codes 1, 2, 3, 4 denote an axis component, a tetrahedral one, and the large
and small components respectively of the 12-point orbit."""
from itertools import permutations, product, combinations
from math import prod
from functools import lru_cache
code=[(1,0,0),(-3,4,3),(3,-3,4),(-1,0,0),(-3,-4,-3),(2,-2,-2),
      (0,1,0),(0,0,-1),(-2,2,-2),(4,3,-3),(4,-3,3),(0,-1,0),
      (3,-4,3),(2,2,2),(-3,3,4),(3,4,-3),(-3,-3,-4),(0,0,1),
      (-4,-3,-3),(3,3,-4),(-2,-2,2),(-4,3,3)]
def coords(s,one=1.):
    c=one/(3*one)**.5 if isinstance(one,float) else one/(3*one).sqrt()
    u=one/(2*one+s*s)**.5 if isinstance(one,float) else one/(2*one+s*s).sqrt()
    vals=[0*one,one,c,u,s*u]
    return [[(1 if k>=0 else -1)*vals[abs(k)] for k in row] for row in code]
def actions():
    for perm in permutations(range(3)):
        for signs in product([-1,1],repeat=3):
            if prod(signs)!=1: continue
            def change(row):
                return tuple(row[k]*signs[k] for k in perm)
            target=[code.index(change(row)) for row in code]
            yield [(3*i+perm.index(a),signs[a]) for i in target for a in range(3)]
@lru_cache(None)
def slots(rank):
    """Expand a list of independent parameters to a signed, symmetric tensor."""
    assert rank in (2,3)
    count=0; index={}
    perms=list(actions())
    for i in range(1 if rank==2 else 66):
        for j in range(66):
            for k in range(j+1):
                key=(i,j,k) if rank==3 else (j,k)
                if key in index:continue
                count+=1
                for p in perms:
                    s=prod(p[l][1] for l in key)
                    row=[p[l][0] for l in key]
                    row[-2:]=sorted(row[-2:],reverse=True)
                    r=tuple(row)
                    if r in index and index[r]!=s*count:index[r]=0
                    elif r not in index:index[r]=s*count
    return count,index
