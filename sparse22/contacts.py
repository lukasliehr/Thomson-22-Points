"""Classify uncompleted contact graphs. Only Python's standard library is needed."""
from collections import Counter, defaultdict
from itertools import combinations as choose
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError('Assertions required')
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
sys.path.insert(0,str(ROOT/'continuation'))
from structure import graph, V, REF, adj, faces, mesh, template

FLEX={(0,6),(3,11),(8,15),(19,21)}
COMMON=graph(264)-FLEX
DIAGONALS={(0,6),(4,10),(8,15),(19,21)}

def action(E,p):
    return {mesh.move(e,p) for e in E}

def canonical(E):
    """Individualize and refine. Return the least leaf and a map onto it."""
    N=adj(E)
    def visit(cells):
        while True:
            parts=[]
            for block in cells:
                bins=defaultdict(set)
                for v in block:
                    bins[tuple(len(b&N[v]) for b in cells)].add(v)
                parts.extend(bins[k] for k in sorted(bins))
            if len(parts)==len(cells):
                break
            cells=parts
        if len(cells)==22:
            p=[-1]*22
            for j,block in enumerate(cells):
                v,=block
                p[v]=j
            return tuple(sorted(action(E,p))),tuple(p)
        i=min((len(b),i) for i,b in enumerate(cells) if len(b)>1)[1]
        return min(visit(cells[:i]+[{v},cells[i]-{v}]+cells[i+1:]) for v in cells[i])
    return visit([set(V)])

def read(raw):
    for line in raw.decode().splitlines()[1:]:
        r,m,d4,edges=line.split()
        W={tuple(map(int,e.split('-'))) for e in edges.split(',')}
        yield int(r),int(m),int(d4),W

def edges(E):
    return ','.join(f'{a}-{b}' for a,b in sorted(E))

def signature(G,k):
    """Partition all 231 pairs by contact status and the common neighbours."""
    D=adj(G)
    hist=Counter()
    for i,j in choose(V,2):
        B=D[i]&D[j]
        linked=any(e in G for e in choose(sorted(B),2))
        hist[(i,j) in G,len(B),linked]+=1
    expected=Counter({(True,2,False):60-5*k,(True,1,False):4*k,
                      (False,0,False):81+2*k,(False,1,False):30+2*k,
                      (False,2,True):60-5*k,(False,2,False):2*k})
    assert hist==expected

def chart():
    """A placement using only genuine contacts on every row and the reference."""
    J=faces(COMMON)
    side=[template.orientation(graph(i)) for i in [264,12279,REF]]
    live={0,3}
    pairs={(0,3)}
    steps=['new\tfirst_parent\tsecond_parent']
    while len(live)<22:
        t=next(t for t in sorted(J) if len(set(t)&live)==2)
        v,=set(t)-live
        a,b=sorted(live&set(t))
        if side[0][a,b]!=v:a,b=b,a
        assert all(M[a,b]==v for M in side)
        live.add(v)
        pairs.update([mesh.edge(v,a),mesh.edge(v,b)])
        steps.append(f'{v}\t{a}\t{b}')
    assert len(pairs)==41 and pairs<=COMMON
    return ('\n'.join(steps)+'\n').encode()

def verify(raw):
    R=graph(REF)
    T={i:graph(i) for i in [264,12279]}
    assert T[264]-T[12279]=={(3,11)} and T[12279]-T[264]=={(4,10)}
    assert T[264]-R=={(8,15)} and R-T[264]=={(7,16)}
    assert len(faces(T[264]&T[12279]))==38
    assert COMMON==T[12279]-DIAGONALS
    assert COMMON<=R and len(COMMON)==56 and len(faces(COMMON))==32
    assert [i for i,B in enumerate(adj(COMMON)) if len(B)==6]==[9,13]
    assert Counter(map(len,adj(COMMON)))=={5:20,6:2}
    assert R-COMMON==(FLEX-{(8,15)})|{(7,16)}
    signature(R,0)
    groups={row:mesh.group_of(mesh.graph(row)) for row in T}
    assert {mesh.move((4,10),p) for p in groups[12279]}==DIAGONALS
    assert {mesh.move((6,13),p) for p in groups[264]}=={(0,6),(6,13)}
    ident,tau=groups[264]
    assert ident==tuple(V)
    assert action(FLEX,tau)=={(6,13),(3,9),(11,19),(8,15)}
    classes={}
    profile=Counter()
    records=['class\trow\tweak_edges\tpermutation_to_class_representative']
    labels=['row\tweak_edges\tdeleted_from_264\tpermutation_to_common_frame']
    counts=Counter()
    for row,m,d4,W in read(raw):
        E=T[row]
        G=E-W
        H=adj(E)
        D=adj(G)
        assert W<=E and 1<=len(W)<=4
        assert Counter(map(len,D))==+Counter({4:d4,5:12+2*len(W)-2*d4,6:10-2*len(W)+d4})
        assert d4==0
        quads=[]
        for i,j in sorted(W):
            a,b=sorted(H[i]&H[j])
            assert len(H[i])==len(H[j])==6 and len(H[a])==len(H[b])==5
            assert len(D[a])==len(D[b])==5
            quads.append({i,j,a,b})
        assert all(not a&b for a,b in choose(quads,2))
        assert all(len(D[v])==5 for q in quads for v in q)
        signature(G,len(W))
        # A relabelling within the chosen completion. In the 12279 case
        # the edge (4,10) is missing, so either diagonal can be used to
        # describe the *contact graph* without any geometric flip.
        if row==12279:
            assert W<=DIAGONALS
            p=next(g for g in groups[row] if (4,10) in action(W,g))
        else:
            p=next(g for g in groups[row] if action(W,g)<=FLEX)
        Y=action(G,p)
        assert COMMON<=Y<T[264] and Y-R<={(8,15)} and 1<=len(R-Y)<=4
        assert len(Y)==60-len(W)
        labels.append(f'{row}\t{edges(W)}\t{edges(T[264]-Y)}\t'+' '.join(map(str,p)))
        key,p=canonical(G)
        if key not in classes:
            classes[key]=(len(classes)+1,G,p)
            profile[len(W),d4]+=1
        j,F,q=classes[key]
        perm=tuple(q.index(v) for v in p)
        assert sorted(perm)==list(V) and action(G,perm)==F
        records.append(f'{j}\t{row}\t{edges(W)}\t'+' '.join(map(str,perm)))
        counts[row,len(W)]+=1
    print('Graphs up to isomorphism',len(classes),'by (insertions, degree-four vertices)',dict(sorted(profile.items())))
    print('Marking orbits by (row, insertions)',dict(sorted(counts.items())))
    print('PASS 56 common contacts, 32 triangles, at most four missing candidate edges and one extra.')
    return {'contacts.tsv':('\n'.join(records)+'\n').encode(),
            'labels.tsv':('\n'.join(labels)+'\n').encode(),
            'chart.tsv':chart(),
            'frame.txt':''.join(f'{a} {b}\n' for a,b in sorted(COMMON)).encode()}

if __name__=='__main__':
    for name,value in verify((HERE/'open.tsv').read_bytes()).items():
        if sys.argv[1:]==['--record']:
            (HERE/name).write_bytes(value)
        assert (HERE/name).read_bytes()==value
