"""Numerically propose 3-point inequalities augmented by degree-classified root shifts."""
from train import *
from typedhist import dense,search
from numpy.polynomial import Legendre
import time,os
def pairclasses(A):
 d=A.sum(1)
 return 1024*A[:,ii,jj]+16*(8*np.minimum(d[:,ii],d[:,jj])+np.maximum(d[:,ii],d[:,jj]))+(A@A)[:,ii,jj]
def details(v):
 e,w=divmod(v,1024); z,c=divmod(w,16)
 a,b=divmod(z,8)
 return e,c,a,b
class Degree(Train):
 def __init__(self,a,eta,H,h=.817,lp=5):
  super().__init__(a,eta)
  self.h=h
  self.lp=lp
  self.dsize=4
  self.nn0=self.base.nk[0]
  self.nk=[self.nn0+self.dsize]+[self.dsize]*self.lp+self.base.nk[1:]
  self.width=sum(k*(k+1)//2 for k in self.nk)-sum(k*(k+1)//2 for k in self.base.nk)
  self.k0=self.base.off[1]-self.base.off[0]
  phys=self.pair_data
  self.pair_data=[];self.extra=[];self.types=[];self.counts=[]
  for key in np.flatnonzero(H):
   e,c,di,dj=details(key)
   d=di+dj
   rec=next(t for t in phys if t[:3]==(e,c,d))
   _,_,_,counts,val,lo,hi=rec
   if di==4 and e:lo=(2*a.a-self.lo[e]-self.hi[e])/(self.hi[e]-self.lo[e])
   self.pair_data.append((e,c,d,counts,val,lo,hi))
   self.counts.append(H[key])
   self.types.append((di-4,dj-4))
   x=Cheb([(self.lo[e]+self.hi[e])*.5-center(e,c,d),(self.hi[e]-self.lo[e])*.5])
   self.extra.append(x*x*eta)
  self.counts=np.array(self.counts)
  assert abs(self.counts.sum()-P)<1e-8
  self.ng=self.g+len(self.counts)
  self.block_offset=self.ng+self.k0
  self.scores=[]
  for (e,c,d,w,v,lo,hi),(di,dj) in zip(self.pair_data,self.types):
   # Build a Chebyshev matrix for each degree combination.
   poly=np.zeros((max(self.nn0,self.lp+1),self.width))
   off=0
   neg=self.base.neg[0];pos=self.base.pos[0]
   nz=neg if not e else pos
   for u in range(self.dsize):
    count=int(di==u)+int(dj==u)
    if count:
     loc=off+(neg if e else 0)
     poly[np.arange(nz),loc+np.arange(nz)]=count*np.sqrt(2)
     poly[0,off+self.nn0+u]=count/(n-1)
    off+=self.nn0+u+1
   y=Cheb([.5*(self.lo[e]+self.hi[e]),.5*(self.hi[e]-self.lo[e])])
   for l in range(1,self.lp+1):
    for u in [di,dj]:poly[0,off+u*(u+1)//2+u]+=1/(n-1)
    p=Legendre.basis(l)(y)
    poly[:len(p.coef),off+dj*(dj+1)//2+di]+=p.coef*(2 if di==dj else np.sqrt(2))
    off+=self.dsize*(self.dsize+1)//2
   assert off==self.width
   self.scores.append(poly)
  print("degrees",len(self.types),"new variables",self.width,flush=True)
 def augmented(self,A,b,T,r):
  # Remove ordinary trace cap row and rebuild it on all extended blocks.
  M=Hist.bin_terms(self,A,T,r)
  fields=np.zeros((len(M),self.width))
  o=r
  for x,p in zip(T,self.scores):
   fields[o:o+len(x)]=-30/(n-2)*(np.polynomial.chebyshev.chebvander(x,p.shape[0]-1)@p)
   o+=len(x)
  start=self.block_offset
  X=np.column_stack([M[:,:start],fields,M[:,start:]])
  X[-1]=0
  off=self.ng
  for m in self.nk:
   X[-1,off+np.cumsum(np.arange(1,m+1))-1]=-1 if m>4 or off==self.ng else -.05
   off+=m*(m+1)//2
  X[-1,-self.base.L:]=-.05
  return X
 def pair_cuts(self,x,T):
  best=0
  for idx,(e,c,d,w,v,lo,hi) in enumerate(self.pair_data):
   o=self.f+3*e*self.a.J
   co=w@x[o:o+3*self.a.J].reshape(3,self.a.J)
   co[0]+=self.cuts[idx]
   pol=Cheb(co)+self.extra[idx]+Cheb(self.scores[idx]@self.shift)
   t=pol.deriv().roots()
   t=t[np.isreal(t)].real
   t=t[(t>lo)&(t<hi)]
   store=np.r_[lo,hi,t]
   bad=pol(store)
   T[idx]=np.unique(np.r_[T[idx],store[bad>1.e-10]])
   best=min(best,-bad.max())
  return best
 def run(self):
  m=self.base; a=self.a
  p=[m.grid(j,m.K+3) for j in range(4)]
  p[3]=p[3][p[3][:,1]>=m.a-1e-10]
  if self.h:
   u,v,w=((p[3].T-self.h**2)/(1-self.h**2))
   p[3]=p[3][1+2*u*v*w-u*u-v*v-w*w>=-1.e-10]
  T=[np.linspace(u,v,a.J+2) for *_,u,v in self.pair_data]
  t0=time.time();best=-np.inf
  for it in range(a.r):
   A,b,r=self.matrix(p,T)
   tol=[5.e-7,1.e-7,2.e-8,5.e-9,1.e-9][min(it,4)]
   A=self.augmented(A,b,T,r)
   x,z,nst,gap,err,bd=dense.solve(A,b,self.nk,m.L,tol=tol,verbose=a.debug,maxiter=125)
   self.typedx=np.zeros(0)
   self.shift=x[self.block_offset:self.block_offset+self.width].copy()
   x=np.r_[x[:self.block_offset],x[self.block_offset+self.width:]]
   self.cuts=x[self.g:self.ng]
   x=np.r_[x[:self.g],x[self.ng:]]
   shift=self.cuts@self.counts/self.C
   x[0]-=shift
   obj=x[0]+shift
   print(f'it {it} ({time.time()-t0:.2f}s) {A.shape} {nst} err {err:.1e} margin {obj*self.C:.7f} dual {bd*self.C:.7f}',end=' ',flush=True)
   if max(abs(x))>1.e5:print('unstable',flush=True);break
   off=0;worst=0
   for j in range(4):
    i=len(p[j]); add,s=self.tri_cuts(x,j)
    worst=min(worst,s.min())
    if it>=2:
     keep=z[off:off+i]>=np.partition(z[off:off+i],max(0,i-a.keep))[max(0,i-a.keep)]
     p[j]=p[j][keep]
    p[j]=np.unique(np.round(np.vstack((p[j],add[s<max(2.e-9,-.005*s.min())])),11),axis=0)
    off+=i
   pworst=self.pair_cuts(x,T)
   est=m.C*(obj+worst)+self.P*pworst
   print(f'est {est:.9f} losses {-worst*m.C:.2e} {-pworst*self.P:.2e}',flush=True)
   if a.out and est>best and err<1.e-5:
    np.savez(a.out+'.npz',low=a.low,x=x,args=np.array([m.n,m.a,m.b,m.K,m.L,m.st,a.J]),test=a.test,gap=self.gap,cap=a.cap,d=a.d,loss=-pworst,typed=self.typedx,bins=a.bins,worst=worst,h=self.h,shift=self.shift,lp=self.lp,nk=self.nk)
    best=est
   if worst>-2.e-9 and pworst>-1e-8 or err>1.e7:break
def extend():
 # Move the feasibility search for all-edge triples to the Gram matrix at the cap radius.
 from pathlib import Path
 here=Path('work/special/typedhist.py')
 s=here.read_text().replace('  an0,an1=np.arccos(hi),np.arccos(lo)','''  hh=getattr(self,'h',0)**2 if j==3 else 0
  an0,an1=np.arccos(np.clip((hi-hh)/(1-hh),-1,1)),np.arccos(np.clip((lo-hh)/(1-hh),-1,1))''').replace('np.cos(grid[ok])','hh+(1-hh)*np.cos(grid[ok])').replace('   y=lib.angular(xx.ctypes.data,par.ctypes.data,gr.ctypes.data)','''   x2=np.arccos(hh+(1-hh)*np.cos(xx))
   y=lib.angular(x2.ctypes.data,par.ctypes.data,gr.ctypes.data)
   gr*=(1-hh)*np.sin(xx)/np.sin(x2)''').replace('out.append(np.cos(res.x))','out.append(hh+(1-hh)*np.cos(res.x))').replace('out.append(np.cos(p0))','out.append(hh+(1-hh)*np.cos(p0))')
 s='\n'.join(line for line in s.splitlines() if 'good&=(' not in line)+'\n'
 s=s.replace('  bounds=list(zip(an0,an1))','''  # Extra boundary starts include caps and collinear triples.
  angle=np.linspace(an0,an1,50)
  extra=[]
  for t in range(3):
   i,j0=(t+1)%3,(t+2)%3
   v,w=np.meshgrid(angle[:,i],angle[:,j0],indexing='ij')
   max0=np.minimum(np.minimum(v+w,2*np.pi-v-w),an1[t])
   min0=np.maximum(abs(v-w),an0[t])
   for edge in (min0,max0):
    q=np.zeros((len(angle),len(angle),3))
    q[:,:,i]=v;q[:,:,j0]=w;q[:,:,t]=edge
    ok=(min0<=max0+1.e-12)
    qp=np.ascontiguousarray(hh+(1-hh)*np.cos(q[ok]))
    score=np.empty(len(qp))
    lib.many(len(qp),qp.ctypes.data,par.ctypes.data,score.ctypes.data)
    map0=np.full(ok.shape,np.inf)
    map0[ok]=score
    keep=ok&(minimum_filter(map0,size=3)==map0)&(map0<5.e-8)
    extra.extend(q[keep][np.argsort(map0[keep])[:18]])
  if len(extra):starts=np.vstack([starts,extra])
  bounds=list(zip(an0,an1))''')
 here.write_text(s)
if __name__=='__main__':
 if sys.argv[1:]==['setup']:extend();sys.exit()
 name,eta,low,a,b,K=sys.argv[1:7]
 trainfile=sys.argv[7]
 A=read_graphs(trainfile,1000)
 H=classes(A)
 deg=np.bincount(pairclasses(A).ravel(),minlength=2048)/len(H)
 binid=int.from_bytes(name.encode(),'little')%1000000
 np.savez(f'bin{binid}.npz',H=np.bincount(H.ravel(),minlength=1024)[None]/len(H))
 gap=float(sys.argv[8]) if len(sys.argv)>8 else float(a)
 lp=int(sys.argv[9]) if len(sys.argv)>9 else 5
 h=float(sys.argv[10]) if len(sys.argv)>10 else .817
 sys.argv=sys.argv[:1]+['22','bins','--bins',str(binid),'--gap',str(gap),low,'--a',a,'--b',b,'--K',K,'--J','8','--keep','460','--r','25','--grid','24','--out',name,'--d','3','12','--cap','12','12']
 aa=args();aa.low=float(low)
 model=Degree(aa,float(eta),deg,h,lp)
 model.run()
 export(name+'.npz')
