from degree import *
from typedhist import lib
def inspect(name):
 raw=np.load(name+'.npz'); x=raw['x']; N,a,b,K,L,st,J=raw['args'];lo=float(raw['low'])
 m=search.Model(22,a,b,int(K),'m',int(L),int(st),0)
 J=int(J);m.low=lo
 g=m.off[0];z=np.r_[x[:g],x[g+6*J:m.gamma+6*J],1.]
 c=-x[0]-m.U/m.C-m.n/m.C*z[m.z:m.gamma].sum()
 print(name,'raw',float(raw['worst']),flush=True)
 for j in range(4):
  par=np.concatenate([[m.n,j,m.K,m.L,m.st,m.degree,m.a,m.b,c,1.,m.low],z[m.z:m.gamma],z[1:1+2*m.st],m.neg,m.pos]+[a.ravel() for a in m.matrices(z)]+[[J],x[g:g+6*J]])
  low,hi=np.array(m.box(j)).T
  if j==3:low[1:]=m.a
  hh=float(raw['h'])**2 if j==3 else 0
  l,r=np.arccos(np.clip((hi-hh)/(1-hh),-1,1)),np.arccos(np.clip((low-hh)/(1-hh),-1,1))
  y,w=np.meshgrid(*np.linspace(l[:2],r[:2],140).T,indexing='ij')
  v=y+w;mx=np.minimum(r[2],np.minimum(v,2*np.pi-v));mn=np.maximum(l[2],np.abs(y-w))
  ys=np.stack([y,w,mn],axis=-1); zs=np.stack([y,w,mx],axis=-1)
  grid=np.vstack((ys[mn<=mx],zs[mn<=mx]))
  p=np.ascontiguousarray(hh+(1-hh)*np.cos(grid));s=np.empty(len(p))
  lib.many(len(p),p.ctypes.data,par.ctypes.data,s.ctypes.data)
  print(j,round(s.min(),9),'t',p[s.argmin()].round(6),flush=True)
if __name__=='__main__':
 for n0 in sys.argv[1:]:inspect(n0)
