"""Cross-check the closed one-parameter formula against all 231 unordered pairs."""
from pathlib import Path
import sys
if not __debug__:raise RuntimeError('Assertions required')
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'local'))
from prove import A,dec,root,dot,pairs

def verify():
    X=root()
    den=10**len(dec)
    s=(A(int(dec))/den).union(A(int(dec)+1)/den)
    u=1/(2+s*s).sqrt()
    v=1/A(3).sqrt()
    data=[(-A(1),3),(A(0),12),(-A(1)/3,6),
          (v,12),(-v,12),(u,24),(-u,24),(s*u,12),(-s*u,12),
          (-(2+s)*u*v,12),((2-s)*u*v,12),(s*u*v,24),
          ((s*s-2)*u*u,6),(-s*s*u*u,12),
          ((1+2*s)*u*u,12),((1-2*s)*u*u,12),(-u*u,24)]
    counts=[0]*len(data)
    for i,j in pairs:
        t=dot(X[i],X[j])
        k,=[k for k,(w,n) in enumerate(data) if t.overlaps(w)]
        counts[k]+=1
    assert counts==[n for w,n in data]
    E=sum(n/(2-2*w).sqrt() for w,n in data)
    assert sum(counts)==231 and sum(n for w,n in data if w>A('.475'))==60
    assert A('185.28753614930758204399720698044504')<E<A('185.28753614930758204399720698044505')
    print('PASS 17 products, 231 unordered pairs, 60 contacts.')
    print('Spectrum energy',E)
if __name__=='__main__':verify()
