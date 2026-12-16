"""The two unfilled cells, a 33-contact inverse, and a 41-contact placement."""
from itertools import combinations as choose
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError('Enable assertions')
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'continuation'))
from structure import graph, V, REF, adj, faces, mesh, template
from contacts import action, read, edges

A=(3,11)
B=(8,15)
H=graph(264)-{A,B}
STEPS=[(3,0,2),(4,0,3),(5,0,4),(6,0,5),(9,3,2),(8,9,2),
       (13,6,5),(14,6,13),(7,6,14),(16,9,8),(17,9,16),(20,14,13),
       (19,20,13),(21,17,16),(18,17,21),(11,18,19)]
RIMS={1:[0,6,7,8,2],10:[3,9,17,18,11,4],
      12:[4,11,19,13,5],15:[7,14,20,21,16,8]}
NEAR={(1,15),(10,12)}


def verify(raw):
    rows=[264,12279,REF]
    T={r:graph(r) for r in rows}
    assert len(H)==58 and len(faces(H))==36
    assert T[12279]-H=={(4,10),B} and H<T[12279]
    assert T[REF]-H=={A,(7,16)} and H<T[REF]
    assert sorted(map(len,adj(H)))==[5]*16+[6]*6
    # All listed conclusions are required of each open marking separately.
    cases=['row\tweak_edges\tmissing_from_264\tpermutation']
    for r,m,d,W in read(raw):
        assert r==264 and 1<=len(W)<=2 and not d
        p=next(p for p in mesh.group_of(mesh.graph(r)) if H<=action(T[r]-W,p)<T[264])
        G=action(T[r]-W,p)
        assert G-H in (set(),{A})
        assert G<T[REF] and B not in G
        assert len(T[REF]-G)<=2
        assert action(W,p)==T[264]-G
        cases.append(f'{r}\t{edges(W)}\t{edges(T[264]-G)}\t'+' '.join(map(str,p)))
    # The only row-dependent triangles in the four disks are the fillings
    # at the two hexagons. No choice of diagonal changes their boundaries.
    omit=set(RIMS)
    for r in rows:
        N=adj(T[r])
        S=template.orientation(T[r])
        for i,j in choose(sorted(omit),2):
            assert j not in N[i]
            assert bool(N[i]&N[j])==((i,j) in NEAR)
        for v,rim in RIMS.items():
            assert not set(rim)&omit and len(set(rim))==len(rim)
            assert len(adj(H)[v])==5 and adj(H)[v]<=N[v]<=set(rim)
            assert len(set(V)-omit-set(rim))>=12
            link=list(rim)
            if v==10 and r!=12279:
                assert S[11,4]==3
                link.remove(4)
            if v==15 and r==REF:
                assert S[16,8]==7
                link.remove(8)
            assert N[v]==set(link)
            assert all(S[a,b]==v for a,b in zip(link,link[1:]+link[:1]))
        live={0,2}
        pairs={(0,2)}
        steps=STEPS+[(v,rim[0],rim[1]) for v,rim in RIMS.items()]
        for j,(v,a,b) in enumerate(steps):
            if j==16:
                assert set(V)-live==omit and len(pairs)==33
            assert a in live and b in live and v not in live
            assert S[a,b]==v and mesh.edge(a,b) in H
            pairs.update([mesh.edge(a,v),mesh.edge(b,v)])
            live.add(v)
        assert len(pairs)==41 and pairs<=H and live==set(V)
    print('PASS 58 common contacts, 36 triangles, two disjoint cells and 33 true contact measurements.')
    print('PASS every competitor is a proper subgraph of the reference. The inserted set contains (8,15).')
    return {'two.tsv':('\n'.join(cases)+'\n').encode(),
            'common58.txt':''.join(f'{a} {b}\n' for a,b in sorted(H)).encode(),
            'placement.tsv':('new\tfirst_parent\tsecond_parent\n'+
                             ''.join(f'{v}\t{a}\t{b}\n' for v,a,b in steps)).encode()}

if __name__=='__main__':
    for name,value in verify((HERE/'open.tsv').read_bytes()).items():
        if sys.argv[1:]==['--record']:
            (HERE/name).write_bytes(value)
        assert (HERE/name).read_bytes()==value
