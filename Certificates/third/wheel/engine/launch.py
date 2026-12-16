"""Numerical proposal only. The exact test is a separate process."""
import os,sys,time,resource
from pathlib import Path
import numpy as np
from cases import Hybrid
from core import NT
import polish

D=int(os.environ.get("D","12"))
L=10
name=os.getenv("TAG","solve")
U=185.287536150
def report(*args):
    print(*args,"seconds",round(time.monotonic()-start,3),"max_kib",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
def checkpoint(step):
    path=Path(name+".snapshot.npz")
    tmp=Path(name+".new.npz")
    np.savez(tmp,step=step,s=h.s,z=h.z,x=h.x,best=best,score=score)
    tmp.replace(path)
def save(a,path):
    tmp=Path(path+".new.npy")
    np.save(tmp,a)
    tmp.replace(path)
start=time.monotonic()
M=Hybrid(D,L)
M.build()
f=M.numerical()
if os.getenv("PROJECT")=="1":
    from reduce import transform
    f=transform(f)
flags=list(M.O.values())
M.entry=[]
M.tripledata.cache_clear()
M.tri.clear()
import gc
del M
gc.collect()
report('built',f.n,'moments',len(f.core),'global',len(f.b),'entries')
h=NT(f)
report('allocated',h.tot,'Hessian slots')
i0=0; best=-1e30;score=-1e30
if os.getenv("RESUME")=="1":
    ck=np.load(name+".snapshot.npz")
    h.s[:]=ck["s"];h.z[:]=ck["z"];h.x[:]=ck["x"];i0=int(ck["step"])
    best=float(ck["best"]);score=float(ck["score"])
    report("resuming",i0)
for i in range(i0+1,101):
    try:h.iter()
    except (ValueError,np.linalg.LinAlgError) as e:
        report("stopped",i,str(e));break
    pp,dd,gap,r1,r2=h.cost()
    report(f'step {i} primal {pp:.12f} dual {dd:.12f} gap {gap:.4g} residuals {r1:.3g} {r2:.3g} weak',*(round(h.x[v],6) for v in flags))
    s=dd-10*r2
    if r2<5e-4 and s>score:
        best=dd;score=s
        save(h.z,name+".npy");save(h.x,name+".primal.npy")
    if os.getenv('SNAPSHOT')=='1' and i%2==0:checkpoint(i)
    if score>U+.0001 and r1<1e-5 and r2<.00002:break
    if score>U+.000001 and gap<1e-9 and r1<1e-6:break
    if pp<U-.00003 and r1<1e-9 and abs(pp-dd)<.00025:break
    if gap<1e-12 and r1<1e-6:break
report("best",best,dict(h.tm))
if score<U-1e-7: sys.exit(3)
if not Path(name+".npy").exists():
    raise RuntimeError("no sufficiently accurate iterate to export")
raw=np.load(name+".npy")
best_z=raw.copy()
best_approx=f.f0-raw@f.b-np.sum(abs(f.c-f.A.T@raw))
for eps in (1e-14,1e-11):
    try:
        z=polish.improve(f,h,raw.copy(),2,eps)
        bound=f.f0-z@f.b-np.sum(abs(f.c-f.A.T@z))
        report('polished estimate',bound)
        if bound>best_approx:
            best_approx=bound;best_z=z.copy()
        if bound>U+1e-6:break
    except (ValueError,np.linalg.LinAlgError) as e:report("polish stop",str(e))
save(best_z,name+".pol.npy")
report("ready for exact check",best_approx)
