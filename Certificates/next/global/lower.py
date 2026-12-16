"""One strict absolute lower bound for all residuals, including the zero-weak case."""
from stored import *
ids=list(map(int,Path('../cells/weak.txt').read_text().split()))
assert sorted(set(ids))==ids and len(ids)==178
raw,G=rows()
covered=[raw[41*i:41*(i+1)] for i in ids]
assert b''.join(covered)==Path('../cells/weak.g6').read_bytes()
assert set(Path('../strong/open.g6').read_bytes().splitlines(True)) <= set(covered)
if '--store' in sys.argv:
    with lzma.open('lower.xz','wb',preset=3) as f:
        for i in ids:f.write(Path(f'floor/{i}.bin').read_bytes())
verify=build()
bounds=[]
with lzma.open('lower.xz','rb') as f:
    for i in ids:
        j,w=struct.unpack('<HB',f.read(3));assert i==j and 0<=w<=32
        factors=np.frombuffer(f.read(1584),'<i2').copy()
        p=np.frombuffer(f.read(2832),'<i8').copy()
        assert p[352]==0
        z=verify(G[i],factors,p,w)
        assert z>0
        value=(Q(z,1<<42)+w*U)/(w+1)
        bounds.append((value,i,w))
    assert not f.read(1)
v,i,w=min(bounds)
print('Rows',len(ids),'weak or all strong. Least bound',v,'row',i,'weight',w)
print('Floor at scale 10^10',v*10**10//1,'SHA256',hashlib.sha256(Path('lower.xz').read_bytes()).hexdigest())
assert v>Q('185.2352723384')
print('PASS common lower bound')
