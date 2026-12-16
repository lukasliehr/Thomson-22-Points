"""Structural consequence of the labelled exclusions, after exact replay."""
from pathlib import Path
from itertools import combinations
from collections import Counter
from math import comb
import json
import sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from inequalities.check_fixed import evaluate, c, f

TREES=(
    ((9,10,8),(10,4,18),(8,1,15)),
    ((13,6,19),(6,0,7),(19,11,21)),
)
HUBS={
    8: ((15,1,9),   (2,7,16)),
    10:((4,18,9),   (3,11,17)),
    6: ((0,7,13),   (1,5,14)),
    19:((21,11,13), (12,18,20)),
}

def polynomial_counts():
    """Coefficients of the generating functions in README.md."""
    def product(a,b):
        out=Counter()
        for (i,j),v in a.items():
            for (r,s),w in b.items():out[i+r,j+s]+=v*w
        return out
    def doubled(a):
        return Counter({(2*i,2*j):v for (i,j),v in a.items()})
    def square(a):
        return product(a,a)
    def values(all_A,one_D=False):
        P=Counter({(1,0):1,(2,2):1})
        R=Counter({(2,1):1})
        if not all_A:
            P.update({(0,0):1,(1,1):1})
            R.update({(1,0):1,(2,2):1})
        if one_D:
            term=product(square(P),product(P,R))
            identity=square(square(P))+term+term+term+term
            fixed=square(doubled(P))
            return identity,fixed,fixed
        z=Counter({(0,1):1})
        F=square(P)+product(P,R)+product(P,R)+product(z,square(R))
        G=doubled(P)+product(z,doubled(R))
        return square(F),square(G),doubled(F)
    def take(a):
        return [sum(a[k,d] for d in range(5+int(k>1))) for k in range(1,7)]
    raw=values(False)
    bad=values(True)
    assert all(v<=a[k] for a,b in zip(raw,bad) for k,v in b.items())
    identity,within,across=[a-b for a,b in zip(raw,bad)]
    fixed=take(identity+within+across+across)
    assert take(identity)==[12,66,216,458,636,460]
    assert all(v%4==0 for v in fixed)
    orbits=[v//4 for v in fixed]
    assert orbits==[3,21,54,125,159,121] and sum(orbits)==483
    print('PASS 12279, orbit counts before any further restrictions',orbits)
    raw=values(False,True)
    bad=values(True,True)
    assert all(v<=a[k] for a,b in zip(raw,bad) for k,v in b.items())
    identity,within,across=[a-b for a,b in zip(raw,bad)]
    fixed=take(identity+within+across+across)
    assert take(identity)==[12,60,164,269,268,120]
    assert all(v%4==0 for v in fixed)
    orbits=[v//4 for v in fixed]
    assert orbits==[3,18,41,71,67,30] and sum(orbits)==230
    print('PASS 12279, conditional orbit counts assuming at most one D insertion',orbits)
    labelled=Counter()
    for j in range(4):
        for r,v in enumerate((1,8,16-j)):
            labelled[j+r]+=comb(4,j)*v
    assert [labelled[k] for k in range(1,7)]==[12,54,112,116,52,0]
    fixed=[labelled[k]+6*int(k==2) for k in range(1,7)]
    assert all(v%4==0 for v in fixed)
    orbits=[v//4 for v in fixed]
    assert orbits==[3,15,28,29,13,0] and sum(orbits)==88
    print('PASS 12279, conditional orbit counts assuming at most one B and one D',orbits)

def hub_check(eligible):
    assert not c.A[8][10] and not c.A[6][19]
    assert {c.edge(i,j) for i,(nbr,_) in HUBS.items() for j in nbr}==eligible
    assert {i for i in c.V if sum(c.A[i])==5}=={j for _,tr in HUBS.values() for j in tr}
    for i,(nbr,tr) in HUBS.items():
        assert sum(c.A[i])==6 and [sum(c.A[j]) for j in nbr]==[6,5,6]
        assert all(not c.A[a][b] for a,b in combinations(nbr,2))
        assert {tuple(c.C[c.edge(i,j)]) for j in nbr}==set(combinations(tr,2))
    for g in c.group:
        for i,(nbr,_) in HUBS.items():assert tuple(g[j] for j in nbr)==HUBS[g[i]][0]
    assert {tuple(g[i] for i in HUBS) for g in c.group}=={
        (8,10,6,19),(10,8,19,6),(6,19,8,10),(19,6,10,8)}
    assert len(c.group)==4
    assert {c.edge(i,nbr[0]) for i,(nbr,_) in HUBS.items()}=={
        (0,6),(4,10),(8,15),(19,21)}
    assert {c.edge(i,nbr[2]) for i,(nbr,_) in HUBS.items()}=={
        c.move((6,13),g) for g in c.group}
    polynomial_counts()

def check(strong):
    c.check_graph(12279)
    assert strong<=c.edges
    trees=[{c.edge(center,leaf) for center,*leaves in groups for leaf in leaves}
           for groups in TREES]
    verts=[{i for e in T for i in e} for T in trees]
    assert c.edges-strong==trees[0]|trees[1]
    assert not verts[0]&verts[1]
    isolated=set(c.V)-verts[0]-verts[1]
    assert isolated=={2,3,5,12,14,16,17,20}
    assert all(sum(c.A[i])==5 for i in isolated)
    assert any({c.move(e,g) for e in trees[0]}==trees[1] for g in c.group)
    for T,S in zip(trees,verts,strict=True):
        assert len(T)==6 and len(S)==7
        reached={min(S)}
        while links:={v for e in T if set(e)&reached for v in e}-reached:
            reached.update(links)
        assert reached==S
    print('PASS 12279, two six-edge trees and eight isolated vertices')
    hub_check(c.edges-strong)

def verify():
    given=json.loads((ROOT/'continuation/restrictions.json').read_text())['12279']
    assert [[[0,6],[4,10],[8,15],[19,21]],1,4] in given['excluded']
    strong=set(map(tuple,given['strong']))
    for name,e in [('fix3',(0,3)),('fix2d6',(0,2)),('fix39',(3,9))]:
        row,bound,weak,ban,mask,k,group=evaluate(ROOT/'inequalities/proofs'/f'{name}.qx')
        assert row==12279 and weak=={e} and ban<=strong and not mask and k==0
        strong.update(c.move(e,g) for g in group)
    check(strong)
    return strong

if __name__=='__main__':
    f.cut()
    verify()
