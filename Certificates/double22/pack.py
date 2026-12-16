"""Proposal only. Write quantized Gram factors for the exact checker."""
from model import *
import numpy as np,lzma
from transport import encode
sys.path.insert(0,str(ROOT/'inequalities'))
from export import factor
D=int(os.getenv('D','8'))
L=9
bits=int(os.getenv('BITS','34'))
tag=sys.argv[1]
cuts=narrow()
M=Fixed(D,L)
M.build()
z=np.load(tag+os.getenv('SUFFIX','.pol')+'.npy')
assert len(z)==len(M.entry)
factors=[factor(z[i:i+n*(n+1)//2],n,bits) for n,i,t,k in M.blocks]
data=dict(D=D,L=L,bits=bits,cut=cuts,factors=factors,settings={})
Path(tag+'.qx').write_bytes(lzma.compress(encode(data),preset=2))
