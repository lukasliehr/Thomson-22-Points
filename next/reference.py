"""Recheck the first weak orbit together with the other three on the actual mesh."""
from pathlib import Path
import sys
if not __debug__:raise RuntimeError('Assertions required')
HERE=Path(__file__).parent.resolve()
ROOT=HERE.parent
sys.path.insert(0,str(HERE/'candidate'))
sys.path.insert(1,str(ROOT/'finish'))
from check import A,check_graph,Checker
from cut import verify
from profile import decode,isos
from hashlib import sha256
verify();check_graph()
raw=(ROOT/'families/weak-open.g6').read_bytes()
assert sha256(raw).hexdigest()=='d367e47dfd9dc9f08ba18476baf21f608d2b01def741ed24d123edbee12001b9'
G=[sum(x<<i for i,x in enumerate(r)) for r in A]
assert len(list(isos(decode(raw[41*10157:41*10158]),G)))==24
for i in [1,2,3,4]:
    path=Path(sys.argv[1]) if i==1 else HERE/'candidate'/f'case{i}.xz'
    Checker(path,i).check()
print('PASS all reference weak orbits')
