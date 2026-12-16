"""Optional absolute lower bound after checking all strict exclusions.
This program never removes a case. Run via absolute.sh on Worldstream."""
from pathlib import Path
import runpy,os,sys,hashlib
from fractions import Fraction
if not __debug__:raise RuntimeError('Assertions required')
HERE=Path(__file__).parent.resolve()
ROOT=HERE.parent
import low
from low import f
f.cut()
path=ROOT/'next/global'
os.chdir(path)
sys.path.insert(0,str(path))
prev=runpy.run_path('lower.py')
A={i:v for v,i,w in prev['bounds']}
G=(ROOT/'families/weak-open.g6').read_bytes().splitlines(True)
left=set(map(int,(HERE/'remaining.txt').read_text().split()))
assert b''.join(G[i] for i in sorted(left))==(HERE/'remaining.g6').read_bytes()
left.update(G.index(r) for r in (ROOT/'next/current-strong.g6').read_bytes().splitlines(True))
assert left<=A.keys()
for path in sorted((HERE/'floors').glob('*.xz')):
    i=int(path.stem)
    assert i in A and i==int(path.name[:-3])
    v=low.lower(path)
    q=Fraction(int(v.numerator),int(v.denominator))
    print('both states row',i,'floor at scale 10^12',q*10**12//1,flush=True)
    A[i]=max(A[i],q)
best,i=min((A[i],i) for i in left)
print('Minimum',best,'row',i,'floor at scale 10^10',best*10**10//1)
assert best>Fraction('185.2503298473')
print('PASS common lower bound on both residual branches.')
