"""Small graph checks behind the three generating polynomials."""
from collections import Counter
from itertools import combinations as choose
import json
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError('Assertions required')
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
sys.path.insert(0,str(ROOT/'continuation'))
sys.path.insert(0,str(ROOT))
from structure import graph,mesh,adj,faces,four_cells,REF
from markings import report
from orbits import stream
from inequalities.structure import check as tree_check

A262={(2,3),(5,6),(11,18),(15,21)}
A264={(0,6),(6,13),(3,9),(3,11),(11,19),(19,21),(8,15)}
WINGS={(3,9),(19,21)}
A12279={(0,6),(4,10),(8,15),(19,21)}
B12279={(1,8),(6,7),(10,18),(11,19)}
D12279={(6,13),(8,9),(9,10),(13,19)}
ROWS=[262,264,12279]


def count_cap(rec,S,k,sign=1):
    # It suffices that the stored excluded set agrees after removing known contacts.
    return any(s==sign and limit==k and set(map(tuple,edges))-set(map(tuple,rec['strong']))==S
               for edges,s,limit in rec['excluded'])


def check_graphs(records):
    assert sorted(records)==ROWS
    data=four_cells([262,264,455,12279])
    labelled=[]
    for word,row in zip(('1100','0100','0000','0110'),ROWS+[REF],strict=True):
        i,p,T=data[word]
        assert i==row and Counter(map(len,adj(T)))=={5:12,6:10}
        if i==REF:
            strong=T
        else:
            rec=records[i]
            forced=set(map(tuple,rec['strong']))
            assert forced<=graph(i)
            rem=graph(i)-forced
            assert rem=={262:A262,264:A264,12279:A12279|B12279|D12279}[i]
            strong={e for e in T if mesh.move(e,p) in forced}
            G=mesh.group_of(mesh.graph(i))
            assert all({mesh.move(e,g) for e in rem}==rem for g in G)
            if i==262:
                assert len(set().union(*map(set,rem)))==8 and count_cap(rec,A262,4)
                assert count_cap(rec,{(2,3),(5,6)},0,-1) and count_cap(rec,{(11,18),(15,21)},0,-1)
                assert len(G)==2 and all(mesh.move(e,G[1])!=e for e in rem)
            elif i==264:
                assert count_cap(rec,WINGS,2)
                assert count_cap(rec,{(0,6),(6,13)},2)
                assert count_cap(rec,{(3,11),(11,19)},2)
                assert len(G)==2 and {e for e in rem if mesh.move(e,G[1])==e}=={(8,15)}
                assert {mesh.move(e,G[1]) for e in WINGS}==WINGS
            else:
                for S,k in ((A12279,4),(B12279,2),(D12279,2)):
                    assert count_cap(rec,S,k)
                tree_check(forced)
            if i!=12279:
                assert all(len(adj(graph(i))[j])==6 for e in rem for j in e)
            N=adj(graph(i))
            assert all(len(set(choose(t,2))&rem)<=1 for t in faces(graph(i)))
            assert all(len(N[i]&N[j])==2 for i,j in rem)
        labelled.append((T,strong))
    shared=set.intersection(*(T for T,strong in labelled))
    comp=set.intersection(*(T for T,strong in labelled[:-1]))
    contacts=set.intersection(*(strong for T,strong in labelled))
    assert (len(comp),len(faces(comp)))==(58,36)
    assert (len(shared),len(faces(shared)))==(57,34)
    assert (len(contacts),len(faces(contacts)))==(47,15)
    print('PASS 58 common competitor edges, 57 with reference, 47 forced common contacts.')
    return contacts


def verify(records):
    contacts=check_graphs(records)
    counts=report(records)
    table,profile=stream(records,counts)
    by_row=Counter()
    for r in table.decode().splitlines()[1:]:
        row,weight,n4,edges=r.split()
        W={tuple(map(int,e.split('-'))) for e in edges.split(',')}
        assert 1<=len(W)<=5 and int(n4)<=3
        assert sum(len(adj(graph(int(row)))[j])==5 for e in W for j in e)<=1
        # A weak component has at most two edges and must be a path.
        N=adj(W)
        assert max(map(len,N))<=2
        for start in set().union(*map(set,W)):
            seen={start}
            while more:={b for a in seen for b in N[a]}-seen:seen.update(more)
            assert len(seen)<=3 and sum(len(N[a]) for a in seen)==2*(len(seen)-1)
        by_row[int(row),len(W)]+=1
    assert {i:[by_row[i,k] for k in range(1,6)] for i in ROWS}=={
        262:[0,2,2,0,0],264:[4,9,10,4,0],12279:[3,15,28,29,13]}
    return counts,table,profile,contacts


if __name__=='__main__':
    data=json.loads((HERE/'restrictions.json').read_text())
    counts,table,profile,_=verify({int(i):s for i,s in data.items()})
    assert counts==(HERE/'markings.tsv').read_text()
    assert table==(HERE/'orbits.tsv').read_bytes() and profile==(HERE/'profile.tsv').read_text()
    print(counts,end='')
