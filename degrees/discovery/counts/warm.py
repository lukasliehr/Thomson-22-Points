"""A search over a single statistic with optional additional multipliers.
All generated proposals are independently rechecked with verify.py."""
from search import *
from mine import search as mins
from export import export

def solve(model,name,steps,kind):
 m=model
 base=[m.grid(j,8) for j in range(4)]
 p=[m.grid(j,14) for j in range(4)]
 if len(sys.argv)>11:
  d=np.load(sys.argv[11]+"-support.npz")
  for j in range(4):
   a,b=np.array(m.box(j)).T
   p[j]=np.unique(np.vstack([base[j],m.allowed(j,d[f"s{j}"].clip(a,b))]),axis=0)
 R=np.array([0.,0.,0.,1.]); H=np.array([-2.,1.,0.,4*m.n-8]); v4=np.array([-10.,0.,1.,15*m.n]); M=np.array([1.,0.,0.,0.])
 coeffs=dict(free=[],H=[-.010*H],Hv=[-.010*H,-.002*v4],H0=[-.010*H,.010*H],V60=[-.010*H,.010*H,-.002*(M-60*R)],V54=[-.010*H,.010*H,.002*(M-54*R)],Hmin=[-.010*H,-.002*v4,-.002*(v4+2*M-5*m.n*R)])[kind]
 fixed=m.goal.copy()
 naux=len(coeffs)
 nc=m.gamma+1+naux
 reg=np.zeros(nc)
 for k,n in enumerate(m.nk):
  i,j,_=basis(n)
  reg[m.off[k]:m.off[k+1]]=(i==j)
 reg*=2.e-5/m.C
 best=-np.inf;t0=time.time()
 for it in range(steps):
  rr=[]
  m.goal=fixed
  for j,r in enumerate(p):
   A,bz=m.rows(j,r);v=np.array([j/(m.n-2),int(j==3),j*(j-1)/2,1/m.C])
   vals=[c@v for c in coeffs]
   rr.append((np.column_stack([A,np.broadcast_to(vals,(len(A),naux))])-reg,bz))
  rr.append((-.01*np.eye(nc)[m.gamma:],np.full(1+naux,.02)))
  A=np.vstack([q[0] for q in rr]); bz=np.hstack([q[1] for q in rr])
  tol=[5.e-7,1.e-7,3.e-8,1.e-8,5.e-9][min(it,4)]
  v,z,nst,gap,err,bd=dense.solve(A,bz,m.nk,m.lp+naux,tol=tol,verbose=False,maxiter=89)
  x=v[:m.gamma+1].copy();x[0]+=v@reg
  m.goal=fixed+sum(c*y for c,y in zip(coeffs,v[m.gamma+1:]))
  print(f'it {it} ({time.time()-t0:.2f}s) {A.shape} {nst} err {err:.1e} bound {x[0]*m.C:.7f} dual {bd*m.C:.7f} gamma {x[m.gamma]:.6g}',end=' ',flush=True)
  off=0;worst=0; losses=[]
  for j in range(4):
   i=len(p[j]); add,s=mins(m,j,x)
   worst=min(worst,s.min()); losses.append(min(0,s.min()))
   if it==2 and len(sys.argv)<12:
    keep=z[off:off+i]>=np.partition(z[off:off+i],max(0,i-[440,500,425,260][j]))[max(0,i-[440,500,425,260][j])]
    p[j]=np.vstack([base[j],p[j][keep]])
   p[j]=np.unique(np.round(np.vstack((p[j],add[s<min(0.,max(-1.e-7,.01*s.min()))])),10),axis=0)
   off+=i
  np.savez(name+"-support.npz",**{f"s{j}":v for j,v in enumerate(p)})
  est=m.C*x[0]+np.dot([672,795,160,40],losses)
  print(f'est {est:.9f} loss {-worst*m.C:.2e} losses {np.round(np.array(losses)*1.e6,3)} goal {m.goal.tolist()}',flush=True)
  cm,ch,cv,dc=m.goal
  cm+=2*ch+10*cv;dc-=(4*m.n-8)*ch+15*m.n*cv
  if est>best:
   best=est
   y=x.copy(); y[0]-=dc/m.C
   np.savez(name+'.npz',x=y,dmax=m.dmax,wide=m.wide,args=np.array([m.n,m.a,m.b,m.K,m.L,m.st,m.degree]),mode=f'{cm/.004}:{ch/.004}:{cv/.004}')
   export(name+'.npz')
  if worst>-3.e-9 or err>1.e7:break
if __name__=='__main__':
 a,b,mode,kind,name=sys.argv[1:6]
 K,L,st,extra,steps=map(int,sys.argv[6:11])
 m=Model(22,float(a),float(b),K,mode,L=L,st=st,degree=extra)
 solve(m,name,steps,kind)
