"""Audit preserved Worldstream chunk logs and stream identity. This does not
replace the graph screens. Supply the older working tree as the sole argument."""
from pathlib import Path
from fractions import Fraction as Q
import hashlib
import re
import sys
if not __debug__:raise RuntimeError('Assertions required')
ROOT=Path(__file__).resolve().parents[1]
OLD=Path(sys.argv[1])
U=Q('185.28753615')
def digest(raw):return hashlib.sha256(raw).hexdigest()

for name in ('spectral/spectral.cpp','maps/screen.c','finish/star.cpp','sieve/tree.py',
             'families/run.py','families/mix.cpp','families/prices.cpp'):
    assert (ROOT/name).read_bytes()==(OLD/name).read_bytes()
print('PASS selected generator filter and screen sources match')
def audit(folder,prefix,N,source,target,expected):
    base=OLD/folder
    before=bytearray()
    after=bytearray()
    m=0
    totals=[]
    floors=[]
    files=sorted(base.glob(prefix+'???.log'))
    assert len(files)==N
    for i,log in enumerate(files):
        assert log.name==f'{prefix}{i:03}.log'
        txt=log.read_text()
        left=log.with_suffix('.left').read_bytes()
        if folder.startswith('families'):
            n,d,r,bound=re.search(r'tested (\d+).*?proved (\d+) remaining (\d+) least checked energy (\S+)',txt).groups()
            floors.append(Q(bound))
        elif folder=='sieve/chunks':
            n,d,r=re.search(r'checked (\d+) excluded (\d+).*?need more (\d+)',txt).groups()
        elif folder.startswith('sieve/'):
            d,r=re.search(r'proved (\d+) remaining (\d+)',txt).groups()
            n=int(d)+int(r)
        else:
            n,d,r=re.search(r'records (\d+) removed (\d+) remain (\d+)',txt).groups()
            assert int(d)==sum(map(int,re.findall(r'(?:round|code) \d+ removed (\d+)',txt)))
        n,d,r=map(int,(n,d,r))
        assert n==d+r and len(left)==41*r
        if source:
            x=log.with_suffix('').read_bytes()
            assert len(x)==41*n
            it=iter(x.splitlines(keepends=True))
            assert all(y in it for y in left.splitlines(keepends=True))
            before.extend(x)
        else:
            assert n==(275000 if i+1<N else 208314)
        after.extend(left)
        totals.append((n,d,r))
    if source=='finish/full-other.g6':
        assert digest(before)=='5a42ee8bfa301cc395fc2917d52fc4e8cedb70ef2cdad0c97d93d1f3edbd3389'
    elif source:assert before==(ROOT/source).read_bytes()
    assert after==(ROOT/target).read_bytes()
    if floors:assert min(floors)>U
    sums=tuple(map(sum,zip(*totals)))
    assert sums==expected
    print('PASS',folder,len(files),'chunks',*sums,'output',digest(after))
    if floors:print('minimum recorded floor',min(floors))
audit('maps/batch','b',226,None,'maps/residual.g6',(62083314,61968551,114763))
audit('finish/chunks','s',58,'maps/residual.g6','finish/remaining.g6',(114763,16481,98282))
audit('finish/chunks2','f',29,'finish/full-other.g6','finish/full-left.g6',(22473,898,21575))
audit('sieve/chunks','a',27,'finish/full-left.g6','sieve/allstrong.g6',(21575,20742,833))
audit('sieve/trees','b',13,'sieve/allstrong.g6','sieve/strong-open.g6',(833,734,99))
audit('sieve/deeper','c',17,'sieve/strong-open.g6','sieve/strong.g6',(99,36,63))
audit('families/chunks','w',179,'finish/remaining.g6','families/weak.g6',(98282,77743,20539))
audit('families/again','w',129,'families/weak.g6','families/weak-open.g6',(20539,4479,16060))
