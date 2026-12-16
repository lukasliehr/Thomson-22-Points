"""Audit the logic of the last 100 mesh tests and ten interval tests.

This is a finite coverage check. It uses certificate headers and plain graph6
records. It neither consumes the stored exclusions TSVs, nor evaluates energies.
It complements, and does not replace, arithmetic verification of the witnesses.
"""
from itertools import combinations, permutations, product
from pathlib import Path
import hashlib
import json
import lzma
import struct

if not __debug__:
    raise RuntimeError("Enable assertions")
ROOT = Path(__file__).resolve().parents[1]
V = range(22)
PAIRS = list(combinations(V, 2))
THREE = list(combinations(V, 3))
A, B = (3, 11), (8, 15)


def header(path):
    with lzma.open(path) as f:
        assert f.read(4) == b"T22Q" and len(f.read(32)) == 32
        n, k = struct.unpack('<II', f.read(8))
        assert n < 1000000 and k > 0
        return json.loads(f.read(n))


def graphs():
    data = (ROOT / 'families/weak-open.g6').read_bytes()
    assert hashlib.sha256(data).hexdigest() == 'd367e47dfd9dc9f08ba18476baf21f608d2b01def741ed24d123edbee12001b9'
    records = data.splitlines()
    for r in map(int, (ROOT/'finish9/weak.txt').read_text().split()):
        s = records[r]
        assert s[0] == 85 and len(s) == 40
        bits = ''.join(format(x - 63, '06b') for x in s[1:])
        assert len(bits) == 234 and bits[231:] == '000'
        T = {(i,j) for i,j in PAIRS if bits[j*(j-1)//2+i] == '1'}
        assert len(T) == 60
        yield r, T


def image(S, p):
    return frozenset(tuple(sorted((p[i],p[j]))) for i,j in S)


def actions(T, N):
    # A directed face determines the images of every adjacent face. Always
    # check every resulting permutation against the actual 60 adjacencies.
    faces = [t for t in THREE if all(e in T for e in combinations(t,2))]
    assert len(faces) == 40 and all(len(N[i] & N[j]) == 2 for i,j in T)
    def extend(target):
        p = dict(zip(faces[0], target))
        while True:
            k = len(p)
            for i,j in T:
                if i not in p or j not in p:
                    continue
                a,b = N[i] & N[j]
                if a not in p and b not in p:
                    continue
                if b not in p:
                    a,b = b,a
                if p[j] not in N[p[i]]:
                    return
                C = N[p[i]] & N[p[j]]
                if p[b] not in C:
                    return
                v, = C - {p[b]}
                if p.get(a,v) != v or (a not in p and v in p.values()):
                    return
                p[a] = v
            if len(p) == k:
                break
        assert len(p) == 22
        if sorted(p.values()) == list(V) and image(T,p) == T:
            return tuple(p[i] for i in V)
    return {p for t in faces for w in permutations(t) if (p := extend(w)) is not None}


def witness_files():
    for pattern in ('continuation/pack/*.qx', 'geometry/proofs/*.qx', 'continuation/joint/*.qx',
                    'equilibrium/proofs/*.qx','continuation/rules/*.qx','close455/455.qx',
                    'sparse22/named/*.qx','inequalities/proofs/fix*.qx', 'sparse22/further/*.qx',
                    'sparse22/cuts/*.qx','sparse22/end/*.qx','sparse22/branches/*.qx'):
        for p in ROOT.glob(pattern):
            if p.name not in {'455-single.qx','455-wheel.qx'}:
                yield p


def forbidden(w, T, N, group, eligible):
    reps = {}
    for e in eligible:
        orbit = set().union(*(image([e], p) for p in group))
        reps[min(orbit)] = orbit
    order = [reps[e] for e in sorted(reps)]
    def unfold(indices):
        assert all(0 <= j < len(order) for j in indices)
        return frozenset().union(*(order[j] for j in indices))
    none = frozenset()
    if 'fixed' in w:
        mode = w['fixed']
        W, K, S = [frozenset(map(tuple,mode[k])) for k in ('weak','ban','mask')]
        assert W | K | S <= T
        # The proof reader verifies the prior for every fixed test. Here we
        # additionally require every prior explicitly, except contacts which
        # follow just from a weak edge's rim and the minimum degree.
        keep = [p for p in group if all(image(H,p)==H for H in (W,K,S))]
        prior = set().union(*(image(mode['prior'],p) for p in keep))
        implied = set()
        for i,j in W:
            for v in N[i] & N[j]:
                implied.update(tuple(sorted((x,v))) for x in (i,j))
            for x,y in ((i,j),(j,i)):
                if len(N[x]) == 5:
                    implied.update(tuple(sorted((x,v))) for v in N[x]-{y})
        K = K | (prior - implied)
        for p in group:
            yield image(W,p),image(K,p),image(S,p),1,mode['min']
    elif 'condition' in w:
        C = w['condition']
        yield none,unfold(C['prior']),unfold(C['set']),1,C['min']
    elif 'prior' in w:
        K = unfold(w['prior'])
        C = w['cut']
        if C is None:
            yield none,K,none,1,0
        else:
            yield none,K,unfold(C['indices']),C.get('sign',1),C['min']
    else:
        assert w['row'] in (454,5997,10154,12272,12280)
        yield none,none,none,1,0


def survivors(T, records):
    N = [{j for j in V if i != j and tuple(sorted((i,j))) in T} for i in V]
    group = actions(T,N)
    eligible = {e for e in T if all(len(N[i])>4 for i in e)}
    conditions = set(test for w in records for test in forbidden(w,T,N,group,eligible))
    live = eligible.copy()
    # If all required contacts have already been established, a forbidden
    # singleton or a forbidden positive count removes the indicated edges.
    while True:
        old = live.copy()
        for L,K,S,sign,k in conditions:
            if live & K:
                continue
            if not L and sign == 1 and k == 1:
                live.difference_update(S)
            elif not S and not k and len(L)==1:
                live.difference_update(L)
            elif not S and not k and not L:
                return group, set()
        if live == old:
            break
    assert len(live)<=14
    result = set()
    for flags in product((False,True),repeat=len(live)):
        W = frozenset(e for e,flag in zip(sorted(live),flags) if flag)
        if not W or any(len(N[i])-sum(i in e for e in W)<4 for i in V):
            continue
        if any(L<=W and not (W&K) and sign*(len(S&W)-k)>=0 for L,K,S,sign,k in conditions):
            continue
        result.add(W)
    return group,result


def interval_cover(actions264, survivors264):
    # Check all open rectangles AND all lower-dimensional boundary strata.
    # The cuts are in thousandths. Doubled coordinates allow exact midpoints.
    files = sorted((ROOT/'finish22/proofs').glob('*.qx'))
    assert len(files)==8
    for target in survivors264:
        boxes = set()
        for marking,box in hypotheses(files):
            for p in actions264:
                if image(marking,p)==target:
                    boxes.add(tuple(sorted((tuple(sorted((p[i],p[j]))),a,b) for i,j,a,b in box)))
        assert boxes
        edges = sorted({e for box in boxes for e,a,b in box})
        assert all(e not in target for e in edges)
        samples = []
        for e in edges:
            knots = {475,795}
            for box in boxes:
                for f,a,b in box:
                    if f==e:
                        assert 475<=a<b<=795
                        knots.update((a,b))
            knots = sorted(knots)
            samples.append([2*x for x in knots]+[x+y for x,y in zip(knots,knots[1:])])
        n = 0
        for point in product(*samples):
            p = dict(zip(edges,point))
            assert any(all(2*a<=p[e]<=2*b for e,a,b in box) for box in boxes)
            n += 1
        print('PASS', sorted(target), n, 'open cells and boundary strata')


def hypotheses(files):
    for path in files:
        w=header(path)
        assert w['row']==264 and w['weak']==[[8,15]]
        yield {B},w['cuts']
    for name in ('lo8','hi8'):
        w=header(ROOT/'double22'/(name+'.qx'))
        (i,j,z),=w['cut']
        assert (i,j)==(0,6)
        yield {A,B},[(i,j,475,-z) if z<0 else (i,j,z,795)]


def main():
    files = list(witness_files())
    assert len(set(files))==len(files)==100
    records=[header(p) for p in files]
    meshes=dict(graphs())
    assert set(meshes)=={w['row'] for w in records} and len(meshes)==9
    for r,T in meshes.items():
        group,left = survivors(T,[w for w in records if w['row']==r])
        print('mesh',r,'group',len(group),'survivors',sorted(sorted(w)for w in left))
        if r==264:
            assert left=={frozenset([B]),frozenset([A,B]),frozenset([(11,19),B])}
            interval_cover(group,left)
        else:
            assert not left
    print('PASS branch logic conditional on the arithmetic tests.')


if __name__=='__main__':
    main()
