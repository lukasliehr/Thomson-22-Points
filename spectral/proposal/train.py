"""Numerical proposal only. The certificate is checked independently by verify.py."""
from graphs import *
from numpy.polynomial import Chebyshev as Cheb
import sys
sys.path.insert(0,'work/special')
from typedhist import Hist,args
from export_hist import export
class Train(Hist):
 def __init__(self,a,eta):
  super().__init__(a)
  self.extra=[]
  for idx,(e,c,d,counts,val,lo,hi) in enumerate(self.pair_data):
   if e and d<10:
    lo=(2*a.a-self.lo[e]-self.hi[e])/(self.hi[e]-self.lo[e])
    self.pair_data[idx]=(e,c,d,counts,val,lo,hi)
   x=Cheb([(self.lo[e]+self.hi[e])*.5-center(e,c,d),(self.hi[e]-self.lo[e])*.5])
   self.extra.append(x*x*eta)
 def bin_terms(self,A,T,r):
  X=super().bin_terms(A,T,r)
  pad=np.zeros(X.shape[1])
  for o,m in zip(self.base.off,self.base.nk):
   pad[o+6*self.a.J+len(self.counts)+np.cumsum(np.arange(1,m+1))-1]=-1
  pad[-self.base.L:]=-.05
  X[-1]=pad
  return X
 def matrix(self,p,T):
  A,b,r=super().matrix(p,T)
  start=r
  for q,z in zip(self.extra,T):
   b[start:start+len(z)]-=30*q(z)/(self.N-2)
   start+=len(z)
  if not T:return A,b,r
  return np.vstack([A,np.zeros(A.shape[1])]),np.r_[b,.5],r
 def pair_cuts(self,x,T):
  best=0
  for idx,(e,c,d,w,v,lo,hi) in enumerate(self.pair_data):
   o=self.f+3*e*self.a.J
   co=w@x[o:o+3*self.a.J].reshape(3,self.a.J)
   co[0]+=self.cuts[idx]
   pol=Cheb(co)+self.extra[idx]
   t=pol.deriv().roots()
   t=t[np.isreal(t)].real
   t=t[(t>lo)&(t<hi)]
   store=np.r_[lo,hi,t]
   bad=pol(store)
   T[idx]=np.unique(np.r_[T[idx],store[bad>1.e-10]])
   best=min(best,-bad.max())
  return best
if __name__=='__main__':
 name,eta,low,a,b,K=sys.argv[1:7]
 trainfile=sys.argv[7] if len(sys.argv)>7 else None
 A=sample(500) if trainfile is None else read_graphs(trainfile,1000)
 H=classes(A)
 binid=int.from_bytes(name.encode(),'little')%1000000
 np.savez(f'bin{binid}.npz',H=np.bincount(H.ravel(),minlength=1024)[None]/len(H))
 gap=float(sys.argv[8]) if len(sys.argv)>8 else float(a)
 sys.argv=sys.argv[:1]+['22','bins','--bins',str(binid),'--gap',str(gap),low,'--a',a,'--b',b,'--K',K,'--J','8','--keep','450','--r','23','--grid','24','--out',name,'--d','3','12','--cap','12','12']
 aa=args();aa.low=float(low)
 model=Train(aa,float(eta))
 model.run()
 export(name+'.npz')
