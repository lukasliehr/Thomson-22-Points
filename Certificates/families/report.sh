#!/usr/bin/env bash
set -euo pipefail
python3 -B - "$@" <<'PY'
import sys
src,directory,dst=sys.argv[1:] if len(sys.argv)>1 else ('../finish/remaining.g6','chunks','weak.g6')
from pathlib import Path
from fractions import Fraction as Q
raw=Path(src).read_bytes()
chunks=sorted(Path(directory).glob('w???'))
assert b''.join(p.read_bytes() for p in chunks)==raw
n=proved=left=0
low=Q(1000)
for p in chunks:
    inp=p.read_bytes()
    out=p.with_suffix('.left').read_bytes()
    row=p.with_suffix('.log').read_text().split()
    assert row[0]=='tested' and row[5]=='proved' and row[7]=='remaining'
    a,b,c=map(int,(row[1],row[6],row[8]))
    assert a==b+c and len(inp)==41*a and len(out)==41*c
    n+=a; proved+=b; left+=c
    lo=Q(row[12])
    assert lo>Q('185.28753615')
    low=min(low,lo)
remainder=b''.join(p.with_suffix('.left').read_bytes() for p in chunks)
Path(dst).write_bytes(remainder)
print('tested',n,'proved',proved,'remaining',left,'minimum verified lower bound',low)
PY
sha256sum "${1:-../finish/remaining.g6}" "${3:-weak.g6}" 
