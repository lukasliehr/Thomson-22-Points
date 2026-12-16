"""Finite deductions on the 47 outstanding graphs plus the tetrahedral mesh.
Pure Python with integer or rational arithmetic. No search and no numerical inputs."""
from pathlib import Path
from collections import Counter
import hashlib, sys
from itertools import combinations as choose, product
from fractions import Fraction as Q
if not __debug__:raise RuntimeError('Assertions required')
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
sys.path.insert(0,str(ROOT/'next/hybrid'))
import mesh
V=range(22)
PAIRS=set(choose(V,2))
REF=10157
START=264
THREE=12280
def edge(i,j):
    assert i!=j
    return (min(i,j),max(i,j))
# Each step gives (new, first parent, second parent). The determinant is positive.
STEPS=[(0,4,5),(12,5,4),(3,4,0),(2,3,0),(1,2,0),(8,2,1),(7,8,1),
       (9,3,2),(10,3,9),(11,12,4),(13,5,12),(6,5,13),(14,6,13),
       (15,7,14),(19,12,11),(20,14,13),(21,20,19),(18,21,19),
       (17,21,18),(16,17,9)]
SWITCH=[(0,6),(3,11),(4,5),(6,7),(8,9),(8,15),(10,17),(13,19),(15,20),(16,21)]
def source():
    ids=list(map(int,(HERE/'weak.txt').read_text().split()))
    raw=mesh.original().splitlines(True)
    assert len(ids)==47 and ids==sorted(set(ids)) and START in ids and REF not in ids
    w=(HERE/'weak.g6').read_bytes()
    assert hashlib.sha256(w).hexdigest()=='c96e7aa739c9766beb3d2b65d334c0e9eb62a00ebbb416f66348546a2e5cbda4'
    assert w==b''.join(raw[i] for i in ids)
    assert (HERE/'strong.g6').read_bytes()==raw[START]==(ROOT/'endgame/strong.g6').read_bytes().splitlines(True)[2]
    assert (HERE/'strong.txt').read_text().split()==['2']
    return sorted(ids+[REF])
def graph(i,p=V):
    A=mesh.graph(i)
    assert sorted(p)==list(V)
    return {e for e in PAIRS if A[p[e[0]]][p[e[1]]]}
def read(name,ids):
    R={};B={}
    for line in (HERE/'labels'/(name+'.tsv')).read_text().splitlines()[1:]:
        i,w,p=line.split('\t');i=int(i)
        assert i not in R
        B[i]=w;R[i]=graph(i,list(map(int,p.split())))
    assert list(R)==ids
    return R,B
def adj(E):
    return [{j for j in V if i!=j and edge(i,j) in E} for i in V]
def faces(E):
    return {t for t in choose(V,3) if set(choose(t,2))<=E}
def replace(E,L):
    # All hinges in this particular replacement must have disjoint face interiors.
    G=adj(E); pairs={};ends=set()
    for a,b in L:
        assert (a,b) in E and (a,b) not in pairs
        c,d=sorted(G[a]&G[b])
        assert (c,d) not in E
        for x in (c,d):
            face=tuple(sorted((a,b,x)))
            assert face not in ends
            ends.add(face)
        pairs[a,b]=(c,d)
    assert len(set(pairs.values()))==len(L)
    return (E-set(L))|set(pairs.values()),pairs
def flips(ids):
    R,W=read('three',ids)
    E=graph(THREE)
    count=Counter()
    for i,w in W.items():
        L=[] if w=='-' else [tuple(map(int,s.split('-'))) for s in w.split(',')]
        assert len(L)<=3 and R[i]==replace(E,L)[0]
        count[len(L)]+=1
    print('Disjoint changes from 12280',dict(sorted(count.items())))
    R,W=read('ten',ids)
    E=graph(START);N,pairs=replace(E,SWITCH);C=E-set(SWITCH)
    assert len(C)==50 and Counter(map(len,adj(C)))=={4:10,5:12} and len(faces(C))==20
    assert W[START]=='0000000000' and W[REF]=='0000010000'
    assert len(set(W.values()))==len(ids)
    D=Counter()
    for i,w in W.items():
        assert len(w)==10 and set(w)<=set('01')
        assert R[i]==replace(E,[e for j,e in enumerate(SWITCH) if w[j]=='1'])[0]
        d=sum(a!=b for a,b in zip(w,W[REF]))
        assert d<=6
        D[d]+=1
    assert set.intersection(*R.values())==C and len(set.union(*R.values()))==70
    print('Common graph',len(C),'edges, 20 triangles, 10 quadrilaterals')
    print('Diagonal pairs',list(pairs.items()))
    print('Changes from candidate in these fixed labels',dict(sorted(D.items())))
def orientation(E):
    # Propagate the direction of face (0,4,5) across every edge.
    G=adj(E); T={}
    todo=[(0,4,5)]
    while todo:
        a,b,c=todo.pop()
        if (a,b) in T:
            assert T[a,b]==c
            continue
        for i,j,k in [(a,b,c),(b,c,a),(c,a,b)]:
            assert edge(i,j) in E and k in G[i]&G[j]
            T[i,j]=k
            h,=(G[i]&G[j])-{k}
            todo.append((j,i,h))
    assert len(T)==120
    assert all(T[a,b]==v for v,a,b in STEPS)
    return T
def boundaries(C,T):
    # Rotate through any deleted diagonals to obtain the boundary of each cell.
    B={(i,j) for e in C for i,j in [e,e[::-1]]};F=[]
    while B:
        i,j=min(B);f=[]
        while (i,j) in B:
            B.remove((i,j));f.append(i);k=T[i,j]
            for _ in V:
                if edge(j,k) in C:break
                k=T[k,j]
            else:raise ValueError('link not closed')
            i,j=j,k
        assert [i,j]==f[:2] and len(f)==len(set(f))
        F.append(tuple(f))
    return tuple(sorted(F,key=len))
def lower_det():
    a,b,l,r=map(Q,['.475','.795','.334978','.515'])
    boxes=[[(a,b)]*3,[(l,a),(r,b),(r,b)]]
    z=min(1+2*x*y*t-x*x-y*y-t*t for box in boxes for x,y,t in product(*box))
    assert z>Q('.047') and 1-b*b>Q('.3679')
    print('Minimum face corner determinant',z)
def positions(ids):
    R,_=read('shared',ids);C=set.intersection(*R.values());U=set.union(*R.values())
    assert len(C)==49 and len(U)==71
    Q0=[(4,5)];live={4,5};aux=set()
    for v,a,b in STEPS:
        assert a in live and b in live and v not in live
        aux.add(edge(a,b))
        Q0.extend([edge(v,a),edge(v,b)])
        live.add(v)
    assert live==set(V) and len(set(Q0))==len(Q0)==41 and set(Q0)|aux<=C
    print('Input pairs',Q0)
    print('Additional parent pairs',sorted(aux-set(Q0)))
    F,={boundaries(C,orientation(E)) for E in R.values()}
    assert Counter(map(len,F))=={3:22,4:5,6:2}
    for f in F:
        D=set(choose(sorted(f),2)) & (U-C)
        assert all(len(D&E)==len(f)-3 for E in R.values())
        if len(f)>3:print('Common cell',f,'local choices',len({frozenset(D&E) for E in R.values()}))
    complementary={tuple(sorted((a,b))) for a,b in choose(U-C,2) if all((a in E)!=(b in E) for E in R.values())}
    assert len(complementary)==11 and len(set.union(*(set(p) for p in complementary)))==22
    print('Eleven complementary pairs',sorted(complementary))
    A=[adj(E) for E in R.values()]
    d=Counter(max(len(g[a]&g[b]) for g in A) for a,b in PAIRS-U)
    assert d=={0:59,1:27,2:58,3:16}
    print('Common nonedges by maximum number of common mesh neighbors',dict(sorted(d.items())))
    print('Fixed coordinates',len(Q0),'common mesh edges',len(C),'common nonedges',len(PAIRS-U))
    return R,C,F
def main():
    ids=source()
    print('Unresolved meshes',len(ids)-1,'plus the candidate')
    print('Degree profiles outside five and six',dict(sorted(Counter((s.count(4),s.count(7)) for s in [list(map(len,adj(graph(i)))) for i in ids if i!=REF]).items())))
    lower_det();flips(ids);positions(ids)
    print('PASS all relabellings and oriented reconstruction steps.')
if __name__=='__main__':main()
