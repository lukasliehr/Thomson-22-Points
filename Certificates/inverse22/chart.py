"""Finite deductions for the three omitted labels."""
from itertools import combinations as choose
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'continuation'))
from structure import four_cells, edge, V, REF, adj, template
from inverse import A, dot, candidate

if not __debug__:
    raise RuntimeError('Enable Python assertions')

STEPS=[(16,8,15),(9,8,16),(2,8,9),(3,2,9),(0,2,3),(1,2,0),
       (4,0,3),(5,0,4),(10,3,9),(21,16,15),(20,21,15),(14,20,15),
       (13,20,14),(6,5,13),(19,20,13),(18,21,19),(11,10,18)]
RIMS={7:[1,6,14,15,8,2],12:[4,11,19,13,5],17:[9,16,21,18,10]}

def verify():
    ids=[262,264,455,12279]
    data=four_cells(ids)
    competitors=[data[w] for w in ('0000','0100','1100','1-8')]
    assert sorted(i for i,_,_ in competitors)==ids
    omit=set(RIMS)
    for row,_,edges in competitors:
        side=template.orientation(edges)
        pairs=[(8,15)]
        live={8,15}
        for v,i,j in STEPS:
            assert v not in live and {i,j}<=live and side[i,j]==v
            pairs.extend([edge(i,v),edge(j,v)])
            live.add(v)
        assert set(V)-live==omit and set(pairs)<=edges
        assert len(set(pairs))==len(pairs)==35
        N=adj(edges)
        for i,j in choose(omit,2):
            assert j not in N[i] and not N[i]&N[j]
        for x,rim in RIMS.items():
            assert set(rim)<=live and len(set(rim))==len(rim)
            # All the boundary edges see x on their positive side, except
            # that there may be an extra triangle (8,2,1) on the rim of 7.
            link=rim
            if x==7 and row!=455:
                assert side[8,2]==1 and side[2,1]==8
                link=rim[:-1]
            assert N[x]==set(link)
            assert all(side[i,j]==x for i,j in zip(link,link[1:]+link[:1]))
    # Only the first product is needed to distinguish the tetrahedral case.
    row,perm,edges=data['0110']
    assert row==REF and (8,15) not in edges
    old,=[list(map(int,line.split('\t')[2].split())) for line in
          (ROOT/'fourth/labels/shared.tsv').read_text().splitlines()[1:]
          if int(line.split('\t')[0])==REF]
    Y=candidate()
    t=dot(Y[old.index(perm[8])],Y[old.index(perm[15])])
    assert t<A('.29443') and t+A('.04055')<A('.334978')
    print('PASS 35 products, common oriented rims, 3 far pairs and reference separation.')

if __name__=='__main__':verify()
