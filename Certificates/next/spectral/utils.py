from pathlib import Path
import numpy as np
import os,sys,ctypes as ct, time
ROOT=Path(os.environ.get("N22_ROOT","../..")).resolve()
N=22;P=231
ii,jj=np.triu_indices(22,1)
def read_graphs(src='families/weak-open.g6',count=None,seed=66):
 raw=np.frombuffer((ROOT/src).read_bytes(),'u1').reshape(-1,41)
 if count is None:ids=np.arange(len(raw))
 elif isinstance(count,int):ids=np.random.default_rng(seed).choice(len(raw),size=count,replace=False)
 else:ids=np.array(count)
 a=raw[ids]; assert np.all(a[:,0]==85) and np.all(a[:,-1]==10)
 assert (a[:,1:-1]>=63).all() and (a[:,1:-1]<=126).all()
 bits=np.unpackbits((a[:,1:-1]-63)[:,:,None],axis=2)[:,:,2:].reshape(len(a),-1)
 assert not np.any(bits[:,231:])
 G=np.zeros((len(a),22,22),'u1')
 G[:,*np.tril_indices(22,-1)]=bits[:,:231]
 G=G+G.transpose(0,2,1)
 return ids,G,np.ascontiguousarray(G[:,ii,jj]),a
