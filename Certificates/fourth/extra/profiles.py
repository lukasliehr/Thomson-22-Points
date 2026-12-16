"""Finite deductions after proving all current strict inequalities."""
from pathlib import Path
import sys
from itertools import combinations as choose
from collections import Counter
if not __debug__:raise RuntimeError('Assertions required')
HERE=Path(__file__).parent.resolve()
sys.path.insert(0,str(HERE.parent))
import atlas as a

def T(E):
    g=a.adj(E)
    assert len(E)==60 and len(a.faces(E))==40
    assert min(map(len,g))>=4 and all(len(g[i]&g[j])==2 for i,j in E)
    return g

def ordinary(E):
    return all(len(v) in (5,6) for v in a.adj(E))

def admissible(E):
    g=T(E)
    for u,v in sorted(E):
        if min(len(g[u]),len(g[v]))<5:continue
        w,z=sorted(g[u]&g[v])
        if (w,z) in E or g[w]&g[z]!={u,v}:continue
        V=E-{(u,v)}|{(w,z)}
        yield V,(u,v,w,z)

def profile(ids):
    assert set(ids)<=set(a.source()) and 264 in ids
    C=Counter();K=Counter()
    for i in [*ids,a.REF]:
        E=a.graph(i);g=T(E);d=list(map(len,g))
        assert set(d)<={4,5,6,7} and d.count(4)<=1 and d.count(7)<=1
        assert d.count(5)==12-2*d.count(4)+d.count(7)
        if i!=a.REF:C[d.count(4),d.count(7)]+=1
        if 4 in d:
            h=[d[j] for j in g[d.index(4)]]
            if 7 not in d:assert h==[6]*4
            else:assert 7 in h and h.count(6)>=2
        if 7 in d:
            h=[d[j] for j in g[d.index(7)]]
            assert h.count(5)+2*h.count(4)>=5
            assert (h.count(5)==7)==(i==2729)
        if ordinary(E):steps=[]
        else:
            opts=[(q,V) for V,q in admissible(E) if ordinary(V)]
            if opts:
                q,H=opts[0]
                T(H);steps=[q]
            else:
                assert i==2729
                q,r,H=next((q,r,W) for V,q in admissible(E) for W,r in admissible(V) if ordinary(W))
                T(H);steps=[q,r]
        if i!=a.REF:K[len(steps)]+=1
        print('row',i,'changes',steps)
    print('Profiles (numbers of 4 and 7)',dict(sorted(C.items())))
    print('Changes to degrees five and six',dict(sorted(K.items())))
    assert C=={(0,0):8,(1,0):13,(0,1):9,(1,1):12} and K=={0:8,1:33,2:1}
    print('PASS at most one degree four and at most one degree seven, adjacent if both occur.')
if __name__=='__main__':profile(list(map(int,(HERE/'weak.txt').read_text().split())))
