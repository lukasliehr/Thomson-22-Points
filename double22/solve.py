from model import *
import time,resource,gc
from core import NT,np
import polish
name=os.getenv('TAG','run')
U=185.28753615
start=time.monotonic()
def report(*args):
    print(*args,round(time.monotonic()-start,1),resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,flush=True)
narrow()
M=Fixed(int(os.getenv('D','8')),9)
M.build()
f=M.numerical()
M.entry=[];M.tri.clear();M.tripledata.cache_clear();del M;gc.collect()
report('built',f.n,'moments',len(f.core),'global',len(f.b),'entries')
h=NT(f)
report('allocated',h.tot)
best=-1e30;score=-1e30
for i in range(1,int(os.getenv('ITERS','93'))+1):
    try:h.iter()
    except (ValueError,np.linalg.LinAlgError) as e:
        report("stopped",i,str(e));break
    pp,dd,gap,r1,r2=h.cost()
    report(f'step {i} primal {pp:.12f} dual {dd:.12f} gap {gap:.4g} residuals {r1:.3g} {r2:.3g}')
    s=dd-10*r2
    if r2<5e-4 and s>score:
        best=dd;score=s
        np.save(name+'.npy',h.z);np.save(name+'.primal.npy',h.x)
    if score>U+.0001 and r1<1e-5 and r2<.00002:break
    if score>U+.000001 and gap<1e-9 and r1<1e-6:break
    if pp<U-.00003 and r1<1e-9 and abs(pp-dd)<.00015:break
    if gap<1e-12 and r1<1e-6:break
report("best",best,dict(h.tm))
if score<U-1e-7:sys.exit(3)
z=polish.improve(f,h,np.load(name+'.npy'),3,1e-14)
report('polished',f.f0-z@f.b-np.sum(abs(f.c-f.A.T@z)))
np.save(name+'.pol.npy',z)
