"""One fixed-size stratified subset of plantri output, for benchmarking only."""
import random,mmap,sys,hashlib
from pathlib import Path
assert sys.version_info[:2] >= (3,10)
n=62500
files=[Path('pool%d.g6'%j) for j in range(8)]
sizes=[p.stat().st_size//41 for p in files]
assert all(p.stat().st_size==41*x for p,x in zip(files,sizes))
t=0
ids=sorted(random.Random(221518).sample(range(sum(sizes)),n))
out=bytearray()
for p,m in zip(files,sizes):
    with p.open('rb') as f, mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ) as g:
        for i in ids:
            if t<=i<t+m:
                row=g[(i-t)*41:(i-t+1)*41]
                assert row[0]==85 and row[-1]==10
                out.extend(row)
    t+=m
assert len(out)==41*n
print('mesh counts',sizes,'sum',sum(sizes),'sample',n,'sha256',hashlib.sha256(out).hexdigest())
Path('pilot.g6').write_bytes(out)
