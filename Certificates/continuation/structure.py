"""Finite deductions after replay. No graph optimizer or solver is required."""
from pathlib import Path
from collections import Counter
import itertools
import sys

if not __debug__:
    raise RuntimeError('Enable Python assertions')
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT/'finish9'))
sys.path.insert(0, str(ROOT/'fourth'))
import template
from atlas import edge, adj, faces, graph, replace, V, REF, mesh

SITES = [(0,6), (4,10), (8,15), (19,21)]
BALANCED = {262,264,12279,REF}


def four_cells(rows):
    base = graph(12279)
    _, changes = replace(base, SITES)
    H = base - set(SITES)
    assert len(set(itertools.chain(*SITES,*changes.values()))) == 16
    assert len(H) == 56 and len(faces(H)) == 32
    assert Counter(map(len,adj(H))) == {5:20,6:2}
    assert [i for i in V if len(adj(H)[i]) == 6] == [9,13]
    data = {}
    for line in (HERE/'switches.tsv').read_text().splitlines()[1:]:
        word, row, labels = line.split('\t')
        p = list(map(int, labels.split()))
        i = int(row)
        assert word not in data and sorted(p) == list(V)
        if '-' in word:
            flip = tuple(map(int,word.split('-')))
            E = replace(base,[flip])[0]
            assert (i,flip)==(455,(1,8))
        else:
            assert len(word)==4 and set(word)<={'0','1'}
            E = replace(base,[e for e,w in zip(SITES,word) if w=='1'])[0]
            assert H <= E
            target = {0:12279,1:264,2:262,3:264,4:12279}[word.count('1')]
            if word in ('0110','1001'):
                target = REF
            assert i == target
        assert E == graph(i,p)
        data[word]=(i,p,E)
    words = {f'{i:04b}' for i in range(16)}
    assert set(data)==words | {'1-8'}
    assert Counter(data[w][0] for w in words) == {REF:2,12279:2,264:8,262:4}
    print('Four disjoint cells on 56 edges and 32 triangles. All 16 choices verified.')
    print('Template diagonal pairs',changes)
    # The orientation word is free up to the supplied isomorphisms. Freeze
    # the last site and use one replacement per exceptional degree pattern.
    select = ['0000','0100','1100','0110','1-8']
    selected = [data[w] for w in select if data[w][0] in set(rows)|{REF}]
    assert sorted(i for i,_,_ in selected) == sorted(rows+[REF])
    assert set(rows)==(BALANCED-{REF})|{455}
    shared = set.intersection(*(E for _,_,E in selected))
    union = set.union(*(E for _,_,E in selected))
    switches = sorted(base-shared)
    assert switches==[(0,6),(1,8),(4,10),(8,15)] and len(shared)==56
    assert replace(base,switches)[0]-base == union-base
    T = [template.orientation(E) for _,_,E in selected]
    # Check all common triangles, including a common placement order.
    F = faces(shared)
    for i,j,k in F:
        assert len({s[i,j]==k for s in T})==1
    live = {0,3}
    measured = {(0,3)}
    order = []
    while len(live)<22:
        u,v,w = next(f for f in sorted(F) if len(set(f)&live)==2)
        new, = {u,v,w}-live
        a,b = sorted({u,v,w}&live)
        if T[0][a,b]!=new:
            a,b=b,a
        assert all(t[a,b]==new for t in T)
        order.append((new,a,b))
        measured.update([edge(a,new),edge(b,new)])
        live.add(new)
    assert len(measured)==41 and measured <= shared
    print('Shared across residuals and candidate',len(shared),'edges',len(F),'faces')
    print('Changing positions',switches)
    print('Start (0,3), then (new,first parent,second parent)',order)
    return data


def inventory():
    _, original = template.inventory()
    closed = list(map(int, (HERE/'closed.txt').read_text().split()))
    rows = list(map(int,(HERE/'weak.txt').read_text().split()))
    assert rows == sorted(set(rows)) and closed == sorted(set(closed))
    assert sorted(rows+closed)==original
    source = mesh.original().splitlines(True)
    assert (HERE/'weak.g6').read_bytes()==b''.join(source[i] for i in rows)
    for ext in ('.g6','.txt'):
        assert (HERE/('strong'+ext)).read_bytes()==b''
    for i in rows+[REF]:
        d = list(map(sum,mesh.graph(i)))
        if i in BALANCED:
            assert Counter(d)=={5:12,6:10}
        elif i==455:
            assert Counter(d)=={4:1,5:10,6:11}
            A = adj(graph(i))
            assert A[2]=={0,1,3,9} and all(d[j]==6 for j in A[2])
        else:
            raise ValueError(f'Unexpected mesh {i}')
    four_cells(rows)
    print('File and graph checks only. Residual rows',rows)
    return closed, rows


if __name__ == '__main__':
    inventory()
