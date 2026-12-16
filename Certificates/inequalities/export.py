"""Pack numerical factors for verification. Imported by fixed.py after a solve."""
import numpy as np
import os,lzma
from pathlib import Path
from core import mat
from transport import encode

def factor(z,n,bits):
    w,v=np.linalg.eigh(mat(z,n))
    keep=w>float(os.getenv('DROP','0'))
    Y=v[:,keep]*np.sqrt(w[keep])
    if not Y.size:return []
    a=np.rint(np.linalg.qr(Y.T,mode='r').T*2**bits)
    assert np.max(abs(a))<2**62
    return a[:,np.any(a,axis=0)].astype(np.int64).tolist()

def pack(M,all_triples,triples,HSET,weak,bans,mask,prior):
    tag=os.environ['TAG'];row=int(os.environ['ROW'])
    bits=int(os.getenv('BITS','27'))
    raw=np.load(tag+'.pol.npy')
    M.build()
    assert len(raw)==len(M.entry)
    if os.getenv('RELAX_COUNT')=='1':
        assert M.blocks[0][:3]==(1,0,('count',1))
        raw[0]=0
    factors=[];terms={};joined=False
    for n,i,name,loc in M.blocks:
        F=factor(raw[i:i+n*(n+1)//2],n,bits)
        if loc and loc[0]=='local':
            assert not joined
            terms.setdefault(loc[1],[]).append(F)
        else:
            if loc and loc[0]=='hinge' and not joined:
                assert list(terms)==triples
                for t in all_triples:factors.extend(terms.get(t,[[]]*8))
                joined=True
            factors.append(F)
    assert joined
    price=lambda name,default:round(float(os.getenv(name,default))*2**(2*bits))
    fixed=dict(weak=sorted(weak),ban=sorted(bans),mask=sorted(mask),prior=sorted(prior),
               min=int(os.getenv('NEED','1')) if mask else 0,
               price=price('PRICE','.1') if weak else 0,
               maskprice=price('MASKPRICE','.05') if mask else 0)
    if os.getenv('EXACT_STATES')=='1':
        fixed['exact_states']=True
    opts=dict(level=2,rich='A',local=True,patches=HSET,join=2,
              compounds='2',endpoints=True,sign=True,rank=True)
    data=dict(row=row,strong=False,gates=1,rims=1,profile='spokes',D=M.D,bits=bits,
              factors=factors,angles=None,four=opts,fixed=fixed)
    dst=Path(tag+'.qx')
    dst.write_bytes(lzma.compress(encode(data),preset=2))
    print('Packed',dst, fixed)
