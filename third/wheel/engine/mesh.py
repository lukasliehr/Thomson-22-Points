"""Decode the indexed graph6 list and find a verified symmetry group."""
from pathlib import Path
from functools import lru_cache
import itertools,hashlib,os
if not __debug__: raise RuntimeError("Enable assertions")
HERE=Path(__file__).resolve().parent
SOURCE=HERE.parents[2]/'families/weak-open.g6'
DIGEST='d367e47dfd9dc9f08ba18476baf21f608d2b01def741ed24d123edbee12001b9'
V=range(22)
pairs=list(itertools.combinations(V,2))
@lru_cache(None)
def original():
    raw=SOURCE.read_bytes()
    assert len(raw)==16060*41 and hashlib.sha256(raw).hexdigest()==DIGEST
    return raw
def graph(row):
    assert type(row) is int and row in range(16060)
    rec=original()[41*row:41*(row+1)]
    assert rec[0]==85 and rec[-1]==10 and all(63<=x<=126 for x in rec[1:-1])
    bits=''.join(format(x-63,'06b') for x in rec[1:-1])
    assert bits[231:]=='000'
    g=[[0]*22 for _ in V]
    for v,(i,j) in zip(bits,((i,j) for j in V for i in range(j))):
        g[i][j]=g[j][i]=int(v)
    assert sum(map(sum,g))==120 and min(map(sum,g))>=4 and max(map(sum,g))<=10
    return g

def group_of(g):
    N={i: {j for j in V if g[i][j]} for i in V}
    common={(i,j):N[i]&N[j] for i in V for j in N[i]}
    assert all(len(v)==2 for v in common.values())
    i=0;j=min(N[i]);k=min(common[i,j])
    group=[]
    for a in V:
        if len(N[i])!=len(N[a]):continue
        for b in N[a]:
            if len(N[j])!=len(N[b]):continue
            for c in common[a,b]:
                perm={i:a,j:b,k:c}
                todo=[(i,j,k),(j,k,i),(k,i,j)]
                done=set()
                while todo:
                    u,v,w=todo.pop()
                    if (u,v) in done:continue
                    done.add((u,v))
                    s=next(iter(common[u,v]-{w}))
                    t=next(iter(common[perm[u],perm[v]]-{perm[w]}))
                    if len(N[s])!=len(N[t]) or perm.get(s,t)!=t or (s not in perm and t in perm.values()):break
                    perm[s]=t;todo.extend([(u,s,v),(s,v,u)])
                else:
                    p=tuple(perm[i] for i in V)
                    assert sorted(p)==list(V) and all(g[p[i]][p[j]]==g[i][j] for i,j in pairs)
                    group.append(p)
    assert group
    return sorted(set(group))

def edge(i,j):return (i,j) if i<j else (j,i)
def move(t,g):return tuple(sorted(g[i] for i in t))
def setup(row):
    g=graph(row)
    perms=group_of(g)
    return g,perms
if __name__=="__main__":
    import sys
    for v in sys.argv[1:]:
        g,G=setup(int(v))
        print(v,len(G),sorted(map(sum,g)),len({min(move(t,a) for a in G) for t in itertools.combinations(V,3)}))

def eligible(profile, i, j, k, p, A, C):
    """Select a principal submatrix of any valid rooted block."""
    e=edge(i,j)
    profile=profile.split('@')[0]
    if profile=='full' or A[i][j]:return True
    if profile=='spokes':return False
    if profile=='wedge':return len(C[e])>=2
    if profile=='near':return len(C[e])>=1
    if profile=='focus':return k+p<=1 or (len(C[e])>=2 and sum(A[i]) in (4,7))
    if profile=='thin':return k+p<=1
    if profile=='blend':return len(C[e])>=2 or k+p<=1
    if profile=='trim':return len(C[e])>=2 or k+p<=2
    if profile=='low':return k+p<=2
    raise ValueError(profile)

def selected(vertices,A,profile):
    """Retain a subset of root representatives for the angular blocks."""
    if '@' not in profile:return vertices
    k=int(profile.split('@')[1])
    assert 0<k<=22
    return sorted(sorted(vertices,key=lambda i:(-abs(2*sum(A[i])-11),i))[:k])
