"""Verify one of two degree-five/six templates for each possible minimizer."""
from pathlib import Path
import sys
from itertools import combinations as choose
from collections import Counter
if not __debug__:raise RuntimeError('Assertions required')
HERE=Path(__file__).parent.resolve()
sys.path.insert(0,str(HERE.parent))
import atlas as a
def verify():
    ids=sorted([*map(int,(HERE/'meshes.txt').read_text().split()),a.REF])
    assert len(set(ids))==len(ids)
    H={i:a.graph(i) for i in [1964,12280]}
    for E in H.values():
        assert sorted(map(len,a.adj(E)))==[5]*12+[6]*10
    L=[];C=Counter()
    for s in (HERE/'two.tsv').read_text().splitlines()[1:]:
        r,k,w,p=s.split('\t');k=int(k);r=int(r);p=list(map(int,p.split()))
        L.append(r)
        T=[] if w=='-' else [tuple(map(int,t.split('-'))) for t in w.split(',')]
        assert len(T)<=2
        E,_=a.replace(H[k],T)
        assert E==a.graph(r,p) and len(E&H[k])>=58 and len(a.faces(E)&a.faces(H[k]))>=36
        C[k,len(T)]+=1
    assert L==ids
    Z=a.replace(H[12280],[(4,11)])[0]
    assert Z==a.graph(1964,[9,10,17,16,8,2,3,11,18,19,21,15,7,1,0,4,12,13,20,14,6,5])
    print('Counts by (template, changes)',dict(sorted(C.items())))
    print('PASS at most two diagonal replacements from one of two adjacent templates.')
if __name__=='__main__':verify()
