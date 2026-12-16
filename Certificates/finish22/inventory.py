"""Independent finite audit of the final cover. No energy arithmetic."""
from pathlib import Path
import csv
import hashlib
import itertools
import json
import lzma
import struct
import sys
if not __debug__:raise RuntimeError('Assertions required')
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
sys.path.insert(0,str(ROOT/'next/hybrid'))
import mesh
A,B=(3,11),(8,15)
a,b,c,d=A,(11,19),(0,6),(6,13)
tau=(13,14,20,19,12,5,6,7,15,21,18,11,4,0,1,8,16,17,10,3,2,9)
L,H=(475,560),(560,795)
def metadata(path):
    with lzma.open(path) as f:
        assert f.read(4)==b'T22Q'
        assert len(f.read(32))==32
        size,k=struct.unpack('<II',f.read(8))
        assert size<1000000 and k>0
        return json.loads(f.read(size))

def inventory():
    raw=(ROOT/'sparse22/open.tsv').read_bytes()
    assert hashlib.sha256(raw).hexdigest()=='b563e97e1a79608f1bad66d069f7cc5af2cfe9ab1e419ad6bf536118814ee6ed'
    G=mesh.graph(264)
    assert sorted(tau)==list(range(22)) and all(G[i][j]==G[tau[i]][tau[j]] for i,j in mesh.pairs)
    assert all(tau[tau[i]]==i for i in mesh.V)
    assert [mesh.move(e,tau)for e in [B,a,b,c,d]]==[B,b,a,d,c]
    assert all(G[i][j] for i,j in [B,a,b,c,d])
    expected={'hi':{a:H,b:H},'L06':{a:L,b:L,c:L,d:L},
              'M06':{a:L,b:L,c:L,d:H},'hh8':{a:L,b:L,c:H,d:H}}
    for j,(r,s) in enumerate(itertools.product(((475,552),(552,795)),((475,581),(581,795)))):
        expected['mm'+str(j)]={a:L,b:H,c:r,d:s}
    files=sorted((HERE/'proofs').glob('*.qx'))
    assert {p.stem for p in files}==set(expected)
    for p in files:
        w=metadata(p)
        assert w['row']==264 and w['weak']==[[8,15]]
        assert w['D']==(8 if p.stem=='hh8' else 6)
        assert w['cuts']==sorted([*e,*q] for e,q in expected[p.stem].items())
    for name,y in [('lo8',-550),('hi8',550)]:
        w=metadata(ROOT/'double22'/(name+'.qx'))
        assert w['cut']==[[0,6,y]] and w['D']==8 and w['L']==9 and w['settings']=={}
    print('PASS two-marking digest, simultaneous swaps and the ten closed-box hypotheses.')
    print('This inventory does not verify positivity or the energy bounds.')

if __name__=='__main__':inventory()
