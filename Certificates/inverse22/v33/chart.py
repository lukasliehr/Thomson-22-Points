"""Finite deductions used in the four-omission construction."""
from itertools import combinations as choose
from pathlib import Path
import sys
import json
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'continuation'))
from structure import four_cells, edge, V, REF, adj, template, mesh, graph, SITES
from inverse import A, dot, candidate

if not __debug__:
    raise RuntimeError('Enable Python assertions')

STEPS=[(7,15,8),(16,8,15),(9,8,16),(2,8,9),(3,2,9),(0,2,3),
       (4,0,3),(5,0,4),(10,3,9),(12,5,4),(13,5,12),(6,5,13),
       (19,13,12),(20,13,19),(21,16,15),(18,21,19)]
RIMS={1:[0,5,6,7,8,2],11:[3,10,18,19,12,4],14:[6,13,20,15,7],17:[9,16,21,18,10]}
STRONG={1:{0,2,6,7},11:{4,10,12,18},14:{6,7,13,20},17:{9,10,16,18}}
NEAR={(1,14),(11,17)}

def verify():
    data=four_cells([262,264,455,12279])
    competitors=[data[w] for w in ('0000','0100','1100')]
    assert sorted(i for i,_,_ in competitors)==[262,264,12279]
    restrictions=json.loads((ROOT/'continuation/restrictions.json').read_text())
    omit=set(RIMS)
    for row,perm,edges in competitors:
        side=template.orientation(edges)
        pairs=[(8,15)]
        live={8,15}
        for v,i,j in STEPS:
            assert v not in live and {i,j}<=live and side[i,j]==v
            pairs.extend([edge(i,v),edge(j,v)])
            live.add(v)
        assert set(V)-live==omit and set(pairs)<=edges
        assert len(set(pairs))==len(pairs)==33
        assert set(pairs[1:])<=graph(12279)-set(SITES)
        N=adj(edges)
        for i,j in choose(sorted(omit),2):
            assert j not in N[i]
            if (i,j) not in NEAR:assert not N[i]&N[j]
        strong=set(map(tuple,restrictions[str(row)]['strong']))
        for x,rim in RIMS.items():
            assert set(rim)<=live and len(set(rim))==len(rim)
            assert sum(x in e for e in NEAR)==1
            assert len(STRONG[x])==4 and STRONG[x]<=N[x]
            for j in STRONG[x]:
                assert mesh.move(edge(x,j),perm) in strong
            link=list(rim)
            if x==1 and row!=262:
                assert side[0,5]==6 and side[5,6]==0
                link.remove(5)
            if x==11 and row==12279:
                assert side[4,3]==10 and side[3,10]==4
                link.remove(3)
            assert N[x]==set(link)
            assert all(side[i,j]==x for i,j in zip(link,link[1:]+link[:1]))
    for x in omit:
        graphs=[adj(E)[x] for _,_,E in competitors]
        assert len(set.intersection(*graphs)-STRONG[x])>=1
        assert len(live-set.union(*graphs))>=12
    row,perm,edges=data['0110']
    assert row==REF and (8,15) not in edges
    old,=[list(map(int,line.split('\t')[2].split())) for line in
          (ROOT/'fourth/labels/shared.tsv').read_text().splitlines()[1:]
          if int(line.split('\t')[0])==REF]
    Y=candidate()
    t=dot(Y[old.index(perm[8])],Y[old.index(perm[15])])
    assert t<A('.29443') and t+A('.04055')<A('.334978')
    print('PASS 33 products, four oriented rims, contact restrictions and reference separation.')

if __name__=='__main__':verify()
