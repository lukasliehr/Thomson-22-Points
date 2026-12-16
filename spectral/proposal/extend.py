"""Dyadic factors for enlarged k=0 block and degree-class Legendre test."""
from degree import *
import json
def augment(name):
 p=Path(name+'.json')
 export(name+'.npz')
 data=json.loads(p.read_text())
 r=np.load(name+'.npz')
 off=1+2*int(r['args'][5])+6*int(r['args'][6])
 d0=int(r['nk'][0])
 n0=d0-4
 q0=n0*(n0+1)//2
 x=np.r_[r['x'][off:off+q0],r['shift']]
 unit=2**data['scale']
 factors=[]
 for size in [d0]+[4]*int(r['lp']):
  idx=np.tril_indices(size)
  M=np.zeros((size,size))
  k=len(idx[0])
  M[idx]=x[:k]/np.where(idx[0]==idx[1],1,np.sqrt(2))
  M=M+M.T-np.diag(np.diag(M))
  x=x[k:]
  M+=np.eye(size)*max(1.e-15,1.e-15-np.linalg.eigvalsh(M)[0])
  L=np.linalg.cholesky(M)
  factors.append(np.rint(L*unit).astype('int64').tolist())
 assert len(x)==0
 data['roots'][0]=[v[:n0] for v in factors[0][:n0]]
 data['augmented']=factors[0]
 data['degree_psd']=factors[1:]
 data['h']=str(float(r['h']))
 p.write_text(json.dumps(data,separators=(',',':'))+'\n')
if __name__=='__main__':
 for name in sys.argv[1:]:augment(name)
