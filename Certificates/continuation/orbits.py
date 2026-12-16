"""Cross-check the marking count by explicit combinations and canonical images."""
from collections import Counter
from itertools import combinations
import json
import lzma

from structure import HERE, V, adj, edge, graph, mesh

if not __debug__:
    raise RuntimeError('Enable Python assertions')


def representatives(row, record):
    T = graph(row)
    N = adj(T)
    group = mesh.group_of(mesh.graph(row))
    strong = set(map(tuple, record['strong']))
    choices = sorted(e for e in T-strong if all(len(N[i])>4 for i in e))
    opp = {e:tuple(N[e[0]] & N[e[1]]) for e in choices}
    rim = {e:{edge(i,j) for i in e for j in opp[e]} for e in choices}
    rules = [(set(map(tuple,S)),s,k) for S,s,k in record['excluded']]
    base = list(map(len,N))
    for k in range(1,7):
        for subset in combinations(choices,k):
            # Reject only the noncanonical images, then check every remaining subset.
            images = {tuple(sorted(mesh.move(e,g) for e in subset)) for g in group}
            if min(images)!=subset:
                continue
            W = set(subset)
            if any(W & rim[e] for e in W):
                continue
            if any(s*(len(S & W)-m)>=0 for S,s,m in rules):
                continue
            degree = base.copy()
            sectors = [0]*22
            for e in W:
                for i in e:
                    degree[i]-=1
                for i in e+opp[e]:
                    sectors[i]+=1
            if min(degree)<4 or degree.count(4)>(4 if k==1 else 5):
                continue
            if any(sectors[i] > (4 if degree[i]==4 else 3) for i in V):
                continue
            yield subset, len(images), degree.count(4)


def stream(records, counts):
    head = 'row\torbit_size\tdegree_four\tweak_edges\n'
    H = Counter()
    rows = [head]
    for i in sorted(records):
        labelled = Counter()
        orbits = Counter()
        for subset, mult, d4 in representatives(i,records[i]):
            k = len(subset)
            labelled[k]+=mult
            orbits[k]+=1
            H[i,k,d4]+=1
            text=','.join(f'{u}-{v}' for u,v in subset)
            rows.append(f'{i}\t{mult}\t{d4}\t{text}\n')
        line, = [line for line in counts.splitlines() if line.startswith(f'{i}\t')]
        values = line.split('\t')
        for col, counter in [(2,labelled),(3,orbits)]:
            assert list(map(int,values[col].split(',')))==[counter[k] for k in range(1,7)]
    profile = ['row\tinsertions\tdegree_four\torbits\n']
    for (i,k,d4),n in sorted(H.items()):
        profile.append(f'{i}\t{k}\t{d4}\t{n}\n')
    print('PASS explicit enumeration matches fixed-set counts.',len(rows)-1,'weak-set orbits.')
    return ''.join(rows).encode(), ''.join(profile)


def check(records, counts, record=False):
    data,profile=stream(records,counts)
    path=HERE/'orbits.tsv.xz'
    table=HERE/'profile.tsv'
    if record:
        path.write_bytes(lzma.compress(data,preset=4))
        table.write_text(profile)
    assert lzma.decompress(path.read_bytes())==data
    assert table.read_text()==profile


if __name__=='__main__':
    records={int(i):s for i,s in json.loads((HERE/'restrictions.json').read_text()).items()}
    check(records,(HERE/'markings.tsv').read_text())
