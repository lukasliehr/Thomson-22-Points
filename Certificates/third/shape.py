"""Finite deductions about the remaining completed triangulations."""
from pathlib import Path
import sys,hashlib
from collections import Counter
from itertools import combinations as choose
if not __debug__:raise RuntimeError('Assertions required')
HERE=Path(__file__).parent.resolve()
ROOT=HERE.parent
sys.path.insert(0,str(ROOT/'next/hybrid'))
import mesh

def profile(i):
    g=mesh.graph(i)
    D=list(map(sum,g))
    assert min(D)>=4 and max(D)<=7
    ds=[]
    for a,b in choose([i for i,d in enumerate(D) if d==4],2):
        hit={a}
        for k in range(1,22):
            hit.update({x for v in hit for x in range(22) if g[v][x]})
            if b in hit:ds.append(k);break
        else:raise ValueError('disconnected mesh')
    return D.count(4),D.count(7),tuple(sorted(ds))

def audit(path):
    base=mesh.original().splitlines(True)
    weak=[int(i) for i in (path/'remaining.txt').read_text().split()]
    assert len(set(weak))==len(weak)
    assert b''.join(base[i] for i in weak)==(path/'remaining.g6').read_bytes()
    strong=(ROOT/'next/current-strong.g6').read_bytes().splitlines(True)
    ids=sorted(set(weak)|{base.index(r) for r in strong})
    assert set(ids)<=set(map(int,(ROOT/'next/weak.txt').read_text().split()))
    patterns={i:profile(i) for i in ids}
    print('Counts (degree 4, degree 7, distances)',dict(sorted(Counter(patterns.values()).items())))
    ex=[i for i,(a,b,ds) in patterns.items() if any(d!=3 for d in ds)]
    print('Exceptions to distance three',ex)
    print('Degree-four maximum',max(a for a,b,d in patterns.values()))
    print('Degree-seven maximum',max(b for a,b,d in patterns.values()))
    print('At most two degree-four vertices, at most one degree-seven vertex')
    assert all(a<=2 and b<=1 for a,b,d in patterns.values())
    assert not ex
    assert all(a+b<=2 for a,b,d in patterns.values())
    pairs4=[i for i in ids if patterns[i][0]==2]
    print('Meshes with two degree-four vertices',pairs4)
    assert set(pairs4)<={6678}
    assert all(len(mesh.group_of(mesh.graph(i)))>=2 for i in pairs4)
    links={4:Counter(),7:Counter()}
    for i in ids:
        g=mesh.graph(i)
        d=list(map(sum,g))
        assert sum(d)==120 and d.count(5)==12-2*d.count(4)+d.count(7)
        if 4 in d and 7 in d:
            j=d.index(7)
            assert any(g[j][a] and d[a]==4 for a in range(22))
        for v,k in enumerate(d):
            if k not in links:continue
            u=tuple(sorted(d[j] for j in range(22) if g[v][j]))
            links[k][u]+=1
            if k==4:assert min(u)>=5 and u.count(5)<=1
            if k==7:assert u.count(4)<=1 and u.count(5)+2*u.count(4)>=5
    for k in (4,7):print('Neighbor degree patterns at',k,sorted(links[k].items()))
    print('If degrees four and seven both occur, the degree-seven vertex has exactly one degree-four neighbor.')
    print('Strong remaining labels', [base.index(r) for r in strong])
    print('Weak rows',len(weak),'distinct open',len(ids))
    print('At most two vertices outside degrees five and six, at most one of degree seven.')
    if not ex:print('Every remaining degree-four pair is at distance three.')
    return ex
if __name__=='__main__':audit(Path(sys.argv[1]) if len(sys.argv)>1 else HERE)
