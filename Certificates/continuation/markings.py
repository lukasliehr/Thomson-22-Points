"""Enumerate a finite superset of surviving weak sets after verified cuts.

The JSON is an output of replay.py. This program alone only audits counts and
does not authenticate any of the supplied energetic restrictions.
"""
from pathlib import Path
import json
from structure import graph, adj, mesh, edge

HERE = Path(__file__).resolve().parent


def count(row, record):
    T = graph(row)
    N = adj(T)
    degree = [len(v) for v in N]
    assert set(degree) <= {4,5,6}
    forbidden = set(map(tuple,record['strong']))
    assert forbidden <= T
    E = sorted(e for e in T-forbidden if min(degree[v] for v in e)>4)
    assert all(max(degree[v] for v in e)==6 for e in E)
    incident = [0]*22
    sectors = [0]*22
    clear = []
    G = mesh.group_of(mesh.graph(row))
    images = []
    for p in G:
        perm = [E.index(mesh.move(e,p)) for e in E]
        assert sorted(perm)==list(range(len(E)))
        images.append([1<<j for j in perm])
    # Each edge mask tracks its two endpoints and the four vertices
    # incident to its quadrilateral. Adjacent weak sides are forbidden.
    for i,(a,b) in enumerate(E):
        c,d = N[a]&N[b]
        assert d not in N[c]
        for j in (a,b):
            incident[j] |= 1<<i
        for j in (a,b,c,d):
            sectors[j] |= 1<<i
        block = {edge(u,v) for u in (a,b) for v in (c,d)}
        clear.append(sum(1<<j for j,e in enumerate(E) if j>i and e not in block))
    rules = []
    for edges, sign, k in record['excluded']:
        S = set(map(tuple,edges))
        assert S <= T and all({mesh.move(e,p) for e in S}==S for p in G)
        rules.append((sum(1<<i for i,e in enumerate(E) if e in S),sign,k))
    have = [0]*7
    fixed = [0]*7
    # A vertex of final degree 5 or 6 has at most three quadrilateral sectors.
    # A fourth sector while its degree is still >=5 cannot be repaired, since
    # losing a further spoke would also give it a fifth sector.
    corners = [e+tuple(N[e[0]]&N[e[1]]) for e in E]
    def visit(available, marks, n, defects, moved):
        while available:
            bit = available & -available
            available -= bit
            i = bit.bit_length()-1
            X = marks|bit
            a,b,c,d = corners[i]
            da = degree[a]-(incident[a]&X).bit_count()
            db = degree[b]-(incident[b]&X).bit_count()
            if da<4 or db<4:
                continue
            new_defects = defects+(da==4)+(db==4)
            if new_defects>5:
                continue
            if n>=4 and any((sectors[j]&X).bit_count() >
                    3+(degree[j]-(incident[j]&X).bit_count()==4) for j in corners[i]):
                continue
            trans = [z|p[i] for z,p in zip(moved,images)]
            if (n>1 or new_defects<=4) and all(sign*((S&X).bit_count()-k)<0 for S,sign,k in rules):
                have[n]+=1
                fixed[n]+=trans.count(X)
            if n<6:
                visit(available & clear[i], X, n+1, new_defects, trans)
    visit((1<<len(E))-1,0,1,degree.count(4),[0]*len(G))
    assert all(v%len(G)==0 for v in fixed)
    orbits = [v//len(G) for v in fixed[1:]]
    return len(E),have[1:],orbits


def report(records):
    lines=['row\teligible\tlabelled_k1_to_k6\torbits_k1_to_k6\tlabelled_total\torbit_total']
    for row in sorted(records):
        n,h,a = count(row, records[row])
        text = lambda L: ','.join(map(str,L))
        lines.append(f'{row}\t{n}\t{text(h)}\t{text(a)}\t{sum(h)}\t{sum(a)}')
    return '\n'.join(lines)+'\n'


if __name__ == '__main__':
    records = {int(i):s for i,s in json.loads((HERE/'restrictions.json').read_text()).items()}
    table = report(records)
    print(table, end='')
    assert table==(HERE/'markings.tsv').read_text()
