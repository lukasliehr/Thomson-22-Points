"""Numerical, approximate spectral dual test for tuning only."""
from graphs import *
from numpy.polynomial import Chebyshev as Cheb
import json
import sys
def rank_min(Y,k=3,z2=0,z1=0):
 n=Y.shape[-1]
 ev,U=np.linalg.eigh(Y-z1)
 ev=ev[:,::-1][:,:k]; U=U[:,:,::-1][:,:,:k]
 shift=(n*(1+z2)-ev.sum(1))/3
 z=(ev+shift[:,None])/(1+z2)
 assert np.min(z)>0
 M=(U*z[:,None,:])@U.transpose(0,2,1)
 return -.5*(1+z2)*(z*z).sum(1)+n*shift-.5*n-.5*n*n*z2/3,-M
class Curves:
 def __init__(self,name,eta=.01,step=.50,samplegrid=750,gap=None,one=None,edge=None,l1=0,l2=0):
  if name.endswith('.json'):
   raw=json.loads(Path(name).read_text()); scale=2**raw['scale']
   lo,a,b=map(float,[raw['lower'],raw['theta'],raw['cap']])
   h=np.array(raw['shares'])/scale
   zz=(np.array(raw['zonal'])/scale)**2
   self.base=C*raw['constant']/scale-n*sum(zz)-U
  else:
   raw=np.load(name+'.npz'); x=raw['x']; N,a,b,K,L,st,J=raw['args'];lo=float(raw['low'])
   self.base=x[0]*C
   h=x[1+2*int(st):1+2*int(st)+6*int(J)].reshape(2,3,int(J))
   zz=x[-int(L):]
  self.z1=l1*zz[0]/eta
  self.z2=l2*3*zz[1]/eta
  self.eta=eta; self.step=step; self.means=np.zeros(1024)
  self.ff={}
  self.val=np.zeros(1024)
  self.raw=(zz,lo,a,b,h,gap,one,edge,samplegrid)
 def load(self,v):
  zz,lo,a,b,h,gap,one,edge,samplegrid=self.raw
  e,c,d=info(v)
  p=-Cheb(np.array([20-d+2*e+c,d-2*e-2*c,c])@h[e],domain=([-1,a] if e==0 else [lo,b]))
  self.means[v]=center(e,c,d)
  low=max(lo if edge is None else edge,lo) if e else -1
  hi=b if e else (gap if gap!=None and c==0 else one if one!=None and c==1 else a)
  if c>0:low=max(low,2*c*max(0,lo)**2/(1+(c-1)*b)-1)
  t=np.linspace(low,hi,samplegrid)
  self.val[v]=np.min(p(t))
  y=p(t)/self.eta-t*t
  ax=[]
  for l in range(len(t)):
   while len(ax)>1 and (y[l]-y[ax[-1]])*(t[ax[-1]]-t[ax[-2]]) <= (y[ax[-1]]-y[ax[-2]])*(t[l]-t[ax[-1]]): ax.pop()
   ax.append(l)
  t=t[ax][::-1]; y=y[ax][::-1]
  x=-.5*np.diff(y)/np.diff(t)
  q=np.r_[-1e5,np.repeat(x,2),1e5]
  tt=np.repeat(t,2); yy=np.repeat(y,2)
  self.ff[v]=(q-tt*self.step,tt,yy)
 def eval(self,A,iterations=25,acc=.6,prt=True):
  labels=classes(A)
  for v in np.unique(labels):
   if v not in self.ff:self.load(v)
  groups=[(np.where(labels==v),self.ff[v]) for v in np.unique(labels)]
  M=np.zeros_like(A,dtype=float); M[:,ii,jj]=self.means[labels]
  M+=M.transpose(0,2,1); d=np.arange(n)
  M[:,d,d]=1
  Y=M.copy(); z=np.zeros_like(labels,dtype=float); y=z.copy()
  hist=self.base+self.val[labels].sum(1)
  best=np.full(len(A),-1e4)
  def score(k,s):print(k,'quantiles',np.percentile(s,[0,1,10,50,90,100]).round(6),'rate',np.mean(s>0),flush=True)
  if prt:score('hist',hist)
  for k in range(iterations):
   value,g=rank_min(Y,z2=self.z2,z1=self.z1)
   X=Y+self.step*g
   X[:,d,d]+=self.step
   arr=X[:,ii,jj]
   for ids,(q,t,f) in groups:
    w=arr[ids]
    z[ids]=np.interp(w,q,t)
    y[ids]=np.interp(w,q,f)
   X[:,ii,jj]+=self.step*z
   X[:,jj,ii]=X[:,ii,jj]
   value,_=rank_min(X,z2=self.z2,z1=self.z1)
   margin=self.base+self.eta*((y+2*z*X[:,ii,jj]).sum(1)+value+X[:,d,d].sum(1))
   if k==0:self.last=X.copy()
   self.last[margin>best]=X[margin>best]
   best=np.maximum(best,margin)
   if prt and (k in [0,1,2,3,5,8,12,16,24,32,49] or k==iterations-1):score(k,best)
   Y=X+acc*(X-M); M=X
  return best
if __name__=='__main__':
 A=sample(250)
 B=read_graphs('../../maps/fullerenes.g6')
 for name in sys.argv[1:]:
  print(name)
  h=Curves(name)
  print('z',h.raw[0])
  h.eval(A,18)
  h.eval(B,18)
