"""Check an ordinary labelled comparison on one residual all-contact mesh."""
from pathlib import Path
import sys
import os
from fractions import Fraction as Q
import hashlib
if not __debug__:raise RuntimeError('Assertions required')
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/'candidate'))
from compact import check16,unpack
check16.use_gmpy2()
sys.path.insert(0,str(root/'finish'))
from profile import decode,P
def verify(row,certificate):
    g=decode(row)
    a,b=Q('.475'),Q('.795')
    ct=unpack(certificate)
    assert ct.sizes==[1]*22 and ct.edges==P and len(ct.triples)==1540
    for i,j in P:
        c=(g[i]&g[j]).bit_count()
        if (g[i]>>j)&1:lo,hi=a,b
        else:
            lo=2*c*a*a/(1+(c-1)*b)-1
            hi=Q('.115') if c==0 else Q('.435') if c==1 else Q('.47')
        q=ct.pair[i,j]
        assert check16.as_fraction(q['lo'])<=lo<hi<=check16.as_fraction(q['hi'])
        assert all(check16.as_fraction(t)==0 for t in q['extra'])
    val=check16.as_fraction(check16.verify(ct)['bound'])
    print('Bound',check16.dec_floor(val,18))
    assert val>Q('185.28753615')
    print('PASS all-contact exclusion, row',row.decode().strip())
def main():
    src=(root/'sieve/strong.g6').read_bytes()
    assert hashlib.sha256(src).hexdigest()=='db6a2925454755656ec7ab666d8903e4e4088492788c4a413de9bc24858ba20b'
    paths=sorted(Path(__file__).resolve().parent.glob('case-*.xz'))
    out=src.splitlines(keepends=True)
    for path in paths:
        k=int(path.stem.split('-')[1])
        verify(out[k],path)
        out[k]=b''
    result=b''.join(out)
    print('Unresolved complete meshes',len(result)//41,hashlib.sha256(result).hexdigest())
    if '--record' in sys.argv:(root/'endgame/strong.g6').write_bytes(result)
    else:assert result==(root/'endgame/strong.g6').read_bytes()
if __name__=='__main__':main()
