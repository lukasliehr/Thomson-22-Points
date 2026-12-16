"""Numerical LP adjustment of six directional shares. Independent replay by verify.py."""
from degtest import *
from typedhist import lib
from scipy.optimize import linprog
from numpy.polynomial.chebyshev import chebvander
import time,os
def samples(m,h,j,step=25):
 low,hi=np.array(m.box(j)).T
 if j==3:low[1:]=m.a
 hh=h**2 if j==3 else 0
 l,r=np.arccos(np.clip((hi-hh)/(1-hh),-1,1)),np.arccos(np.clip((low-hh)/(1-hh),-1,1))
 y,w=np.meshgrid(*np.linspace(l[:2],r[:2],step).T,indexing='ij')
 v=y+w;mx=np.minimum(r[2],np.minimum(v,2*np.pi-v));mn=np.maximum(l[2],np.abs(y-w))
 grid=np.vstack([np.stack([y,w,mn+f*(mx-mn)],axis=-1)[mn<=mx] for f in np.linspace(0,1,step)])
 parts=[grid]
 for t in range(3):
  i,k=(t+1)%3,(t+2)%3
  y,w=np.meshgrid(np.linspace(l[i],r[i],step*3),np.linspace(l[k],r[k],step*3),indexing='ij')
  v=y+w;mx=np.minimum(r[t],np.minimum(v,2*np.pi-v));mn=np.maximum(l[t],np.abs(y-w))
  for z in [mn,mx]:parts.append(np.roll(np.stack([z,y,w],axis=-1)[mn<=mx],t,axis=-1))
 return np.ascontiguousarray(hh+(1-hh)*np.cos(np.vstack(parts)))
def residual(name):
 raw=np.load(name+'.npz'); x=raw['x']; N,a,b,K,L,st,J=raw['args'];lo=float(raw['low'])
 m=search.Model(22,a,b,int(K),'m',int(L),int(st),0)
 J=int(J);m.low=lo
 g=m.off[0];z=np.r_[x[:g],x[g+6*J:m.gamma+6*J],1.]
 c=-x[0]-m.U/m.C-m.n/m.C*z[m.z:m.gamma].sum()
 mats=[];rhs=[]
 for j in range(4):
  par=np.concatenate([[m.n,j,m.K,m.L,m.st,m.degree,m.a,m.b,c,1.,m.low],z[m.z:m.gamma],z[1:1+2*m.st],m.neg,m.pos]+[a.ravel() for a in m.matrices(z)]+[[J],x[g:g+6*J]])
  p=samples(m,float(raw['h']),j,29);s=np.empty(len(p))
  lib.many(len(p),p.ctypes.data,par.ctypes.data,s.ctypes.data)
  print(j,round(s.min(),9),'t',p[s.argmin()].round(6),flush=True)
  mat=np.zeros((len(p),6*J))
  for i,t in enumerate(p.T):
   e=int(i>=3-j)
   low,hi=m.box(j)[i]
   off=(3*e+j-e)*J
   mat[:,off:off+J]+=chebvander((2*t-low-hi)/(hi-low),J-1)
  mats.append(mat);rhs.append(s*1.e6)
 return list(zip(mats,rhs))
def terms(name,eta):
 h=DC(name+'.json',eta,.47,420)
 A=read_graphs('../../maps/sample7.g6',275)
 labels=pairclasses(A)
 h.eval(A,18,prt=False)
 X=h.last[:,ii,jj]
 z,lo,a,b,w,*_=h.raw
 counts=np.bincount(labels.ravel())/len(A)
 mats=[];rhs=[];objective=[]
 for v in np.unique(labels):
  y=X[labels==v]
  q,t,f=h.ff[v]
  c0=np.linspace(max(y.min(),-.99),min(y.max(),.99),121)
  neg=-np.min(f[:,None]+2*t[:,None]*c0[None,:],axis=0)
  e,c,d1,d2=details(v)
  d=d1+d2
  p=-Cheb(np.array([20-d+2*e+c,d-2*e-2*c,c])@w[e],domain=([-1,a] if e==0 else [lo,b]))
  grid=np.linspace(t.min(),t.max(),101)
  vals=p(grid)
  slot=slice(h.neg,-4) if e else slice(0,h.neg)
  for di in (d1-8,d2-8):
   vals-=2*Cheb(h.aug[di,slot],domain=p.domain)(grid)+h.aug[di,di]/(n-1)
  for l,M in enumerate(h.cls,1):
   vals-=2*Legendre.basis(l)(grid)*M[d1-4,d2-4]+(M[d1-4,d1-4]+M[d2-4,d2-4])/(n-1)
  lim=vals-eta*grid*grid+eta*np.min(neg[None,:]+2*grid[:,None]*c0[None,:],axis=1)
  M=np.zeros((len(grid),48)); q=(2*grid-sum(p.domain))/(p.domain[1]-p.domain[0])
  for k,m in enumerate([20-d+2*e+c,d-2*e-2*c,c]):M[:,8*(3*e+k):8*(3*e+k+1)]=m*chebvander(q,7)
  mats.append(M);rhs.append(lim*1.e6);objective.append(counts[v])
 return mats,rhs,np.array(objective)
def run(name,eta):
 raw=json.loads(Path(name+'.json').read_text())
 M,b,counts=terms(name,eta)
 RV=residual(name)
 nvar=48+len(counts)
 mat=np.zeros((sum(map(len,b)),nvar))
 mat[:,:48]=np.vstack(M)
 offs=0
 for i,t in enumerate(b):
  mat[offs:offs+len(t),i+48]=-1
  offs+=len(t)
 obj=np.r_[np.zeros(48),counts]
 y=np.zeros(48)
 lower=np.concatenate(b)
 selected=[np.zeros(len(s),dtype=bool) for m,s in RV]
 for it in range(10):
  worst=[-np.min(r+t@y) for t,r in RV]
  print("worst",np.round(worst,6),flush=True)
  for z,(t,r) in enumerate(RV):
   ids=np.argsort(r+t@y)[:90]
   selected[z][ids]=True
  mat0=np.vstack([-t[s] for s,(t,r) in zip(selected,RV)])
  bb=np.r_[lower,np.concatenate([r[s] for s,(t,r) in zip(selected,RV)])]
  A=np.vstack([mat,np.pad(mat0,((0,0),(0,len(counts))))])
  sol=linprog(obj,A,bb,bounds=[(-100.,100.)]*48+[(None,None)]*len(counts),method='highs',options={'threads':1})
  assert sol.success,sol.message
  print(it,"obj",sol.fun,flush=True)
  y=sol.x[:48]
  if max(worst)<1.e-5:break
 out=raw.copy()
 out['shares']=(np.array(raw['shares'])+np.rint((2**raw['scale'])*1.e-6*y).astype('int64').reshape(2,3,8)).tolist()
 Path(name+'p.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':run(sys.argv[1],float(sys.argv[2]))
