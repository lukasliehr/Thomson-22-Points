"""Finite check of the single-template description on the nine rows and reference."""
from itertools import combinations
from collections import Counter
import sys
from check9 import ROOT, HERE, inventory
sys.path.insert(0, str(ROOT / 'fourth'))
import atlas

BASE = 12279
SITES = [(0, 2), (0, 6), (1, 8), (5, 13), (8, 9), (19, 21)]


def orientation(edges):
    # Traverse all triangular faces with opposite directions on each shared edge.
    neighbors = atlas.adj(edges)
    todo, side = [(0, 3, 4)], {}
    while todo:
        a, b, c = todo.pop()
        if (a, b) in side:
            assert side[a, b] == c
            continue
        for i, j, k in ((a, b, c), (b, c, a), (c, a, b)):
            assert j in neighbors[i] and k in neighbors[i] & neighbors[j]
            side[i, j] = k
            other, = (neighbors[i] & neighbors[j]) - {k}
            todo.append((j, i, other))
    assert len(side) == 120
    return side


def run():
    _, weak = inventory()
    base = atlas.graph(BASE)
    _, opposite = atlas.replace(base, SITES)
    assert len(base) == 60 and len(atlas.faces(base)) == 40
    print('Diagonal pairs', list(opposite.items()))
    rows, graphs, words = [], [], []
    for line in (HERE / 'template.tsv').read_text().splitlines()[1:]:
        number, word, perm = line.split('\t')
        i = int(number)
        assert len(word) == 6 and set(word) <= set('01') and word.count('1') <= 2
        switches = [e for e, v in zip(SITES, word) if v == '1']
        E, _ = atlas.replace(base, switches)
        assert E == atlas.graph(i, list(map(int, perm.split())))
        assert len(E & base) >= 58 and len(atlas.faces(E) & atlas.faces(base)) >= 36
        rows.append(i)
        graphs.append(E)
        words.append(word)
    assert rows == sorted(weak + [atlas.REF]) and len(set(words)) == 10
    shared = set.intersection(*graphs)
    assert shared == base - set(SITES) and len(shared) == 54
    assert len(set.union(*graphs)) == 66
    faces = atlas.faces(shared)
    assert len(faces) == 28
    sides = [orientation(E) for E in graphs]
    # Check that all these faces have a common orientation after one global choice.
    for i, j, k in faces:
        assert len({s[i, j] == k for s in sides}) == 1
    # Greedy placement using only the 28 fixed triangular faces.
    live, pairs, order = {0, 3}, [(0, 3)], []
    while len(live) < 22:
        f = next(set(f) for f in sorted(faces) if len(live.intersection(f)) == 2)
        v, = f - live
        a, b = sorted(f & live)
        if sides[0][a, b] != v:
            a, b = b, a
        assert all(s[a, b] == v for s in sides)
        order.append((v, a, b))
        pairs.extend([atlas.edge(a, v), atlas.edge(b, v)])
        live.add(v)
    assert len(order) == 20 and len(set(pairs)) == len(pairs) == 41 and set(pairs) <= shared
    print('Changes per word', dict(sorted(Counter(w.count('1') for w in words).items())))
    print('Start with (0, 3). Oriented steps (new vertex, first parent, second parent)')
    print(order)
    print('PASS 54 common edges, 28 common faces, 6 quadrilaterals, 41 reconstruction inputs.')


if __name__ == '__main__':
    run()
