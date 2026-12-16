from bench import *
from fractions import Fraction as Q
import json
data=json.load(open('poly.json'))
p=np.zeros((2000,16))
for k,vs in data['table'].items():p[int(k),:len(vs)]=list(map(Q,vs))
B=float(Q(data['base']))
ii,jj=np.triu_indices(22,1)
names=np.arange(231)
def graph(M):
 A=np.zeros((22,22),int);A[ii,jj]=M;A+=A.T.copy()
 d=A.sum(1)
 c=(A@A)[ii,jj]
 v=1000*M.astype(int)+100*c+10*np.minimum(d[ii],d[jj])+np.maximum(d[ii],d[jj])
 return v,c,d
def assess(M,x):
 v,c,d=graph(M)
 ee=M.astype(bool)
 y=x[:792].reshape(-1,22)
 gram=np.add.reduceat(y[:,ii]*y[:,jj],[0,12,17,22,25,28,32],axis=0).T
 t=np.linspace(np.where(ee,.334978,-1),np.where(ee,.795,np.where(c==0,.115,np.where(c==1,.435,.475))),512).T
 L=np.polynomial.legendre.legvander(t,7)[:,:,1:]
 f=1/np.sqrt(2-2*t)-2*(L*gram[:,None,:]).sum(2)
 q=np.polynomial.polynomial.polyval(t.T,p[v].T,tensor=False).T
 assert q.shape==t.shape
 print('p-sum at minima',B+np.min(q,axis=1).sum(),'p-sum at f',B+q[names,f.argmin(1)].sum(),'p-sum range',q.min(),q.max())
if __name__=='__main__':
 G=mesh()
 for k in sample(400)[:10]:assess(G[k],np.load('runs/%05d.npy'%k))
 np.asarray(p,'d').tofile('P.bin')
