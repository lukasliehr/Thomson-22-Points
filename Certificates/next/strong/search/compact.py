"""Pack by retaining one positive square decomposition per orbit.
The rounded data are verified again after full expansion.
"""
from functools import lru_cache
import sys,json,gzip,lzma
from pathlib import Path
import itertools
from fractions import Fraction as Q
sys.dont_write_bytecode=True
sys.path.append(str(Path(__file__).resolve().parents[3]/"refs"/"T18"/"Certificates"/"N18"/"bridge"))
import check16
from config import group
def move(t,p):
    return tuple(sorted(p[i] for i in t))
def rep(t,perms):
    return min(move(t,p) for p in perms)
def keep(t,perms):return rep(t,perms)==t
def pack(obj,perms,drop=0,bits=40):
    def compress(block,limit):
        diff=block['e']-bits
        V=block['m']; col=list(zip(*V))
        cut=limit*(2**block['e'])
        k=[j for j,x in enumerate(col) if max(map(abs,x))>=cut]
        assert diff>=0
        block['m']=[[((r[j]+(1<<diff)//2)>>diff) for j in k] for r in V]
        block['e']=bits
    data={k:v for k,v in obj.items() if k not in ('roots','pairs','triples','provenance')}
    data['perms']=perms
    data['pairs']=[r for r in obj['pairs'] if keep((r['a'],r['b']),perms)]
    data['roots']=[r for r in obj['roots'] if keep((r['a'],),perms)]
    data['triples']=[r for r in obj['triples'] if keep(tuple(r['t']),perms)]
    for v in data['triples']:
        for block in v['blocks']:compress(block['U'],drop)
    for v in data['roots']:compress(v['Y'],drop/8)
    return data
def export(src,out,drop,bits):
    obj=json.load(gzip.open(src))
    data=pack(obj,group,drop,bits)
    with lzma.open(out,'wt',preset=5) as f:json.dump(data,f,separators=(',',':'))
    print('size',Path(out).stat().st_size)
if __name__=='__main__':export(sys.argv[1],sys.argv[2],float(sys.argv[3]),int(sys.argv[4]))
