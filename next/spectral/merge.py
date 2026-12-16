"""Combine independent single-record certificates in input order."""
from witness import *
records={}
def add(b):
    assert len(b)%SIZE==0
    for p in range(0,len(b),SIZE):
        i=HEADER.unpack_from(b,p)[0]
        assert i not in records
        records[i]=b[p:p+SIZE]
add(lzma.decompress(Path('first.xz').read_bytes()))
for p in Path(sys.argv[1]).glob('w????.proof'):
    add(p.read_bytes())
raw=b''.join(records[k] for k in sorted(records))
Path('merged.xz').write_bytes(lzma.compress(raw,preset=5))
