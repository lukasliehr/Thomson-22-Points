from pathlib import Path
import numpy as np
n=22
P=n*(n-1)//2
C=P*(n-2)//3
U=185.287536150
ii,jj=np.triu_indices(n,1)
def read_graphs(path,size=0,seed=66):
 raw=np.frombuffer(Path(path).read_bytes(),'u1')
 raw=raw[:41*(len(raw)//41)].reshape(-1,41)
 if size>0 and len(raw)>size:raw=raw[np.random.default_rng(seed).choice(len(raw),size=size,replace=False)]
 assert np.all(raw[:,0]==n+63) and np.all(raw[:,-1]==10)
 bits=raw[:,1:-1]-63
 pairs=np.unpackbits(bits[:,:,None],axis=2)[:,:,2:].reshape(len(raw),-1)[:,:P]
 A=np.zeros((len(raw),n,n),'i')
 A[:,*np.tril_indices(n,-1)]=pairs
 return A+A.transpose(0,2,1)
def classes(A):
 deg=A.sum(1)
 common=A@A
 return (512*A[:,ii,jj]+16*(deg[:,ii]+deg[:,jj])+common[:,ii,jj]).astype(int)
def info(a):
 e,l=divmod(a,512)
 d,c=divmod(l,16)
 return e,c,d
def center(e,c,d):
 if e:return float(np.clip(.677-.048*(d-11)+.017*(2-c),.50,.74))
 if c==0:return -.67-.026*(d-11)
 if c==1:return -.13-.11*(d-11)
 return float(np.clip(.124-.102*(d-11)+.10*(c-2),-.24,.34))
def paths():
 import glob
 return ['../../maps/tri22.g6'] if Path('../../maps/tri22.g6').exists() else glob.glob('../../maps/tri?.g6')
def sample(k=400):return np.concatenate([read_graphs(p,k//len(paths())) for p in paths()])
