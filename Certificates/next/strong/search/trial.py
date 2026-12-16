import reduced,polish,support,os
import numpy as np
from pathlib import Path
from config import group,pairs,config,boxes,case,Q
import sys,time,json
name,D,L=sys.argv[1:]
if not os.environ.get("N22_PLAIN"):
    if os.environ.get("N22_FORCE"):
        import force
        force.install()
    else:
        support.install()
    Path(name+'.price').write_text(json.dumps(support.prices()))
cfg=config(name,boxes(),0,int(L),int(D))
if os.environ.get('N22_FAR_ORDER'):cfg['far_order']=int(os.environ['N22_FAR_ORDER'])
Path(name+'.json').write_text(json.dumps(cfg))
start=time.monotonic()
m,f,h=reduced.build(cfg,group)
best=-1e30; saved=None
for i in range(90):
    try:h.iter()
    except (ValueError,np.linalg.LinAlgError) as e:
        print('stop',str(e));break
    pp,dd,gap,r1,r2=h.cost()
    print('%d %.2f pp %.12f dd %.12f gap %.3g %.3g %.3g'%(i+1,time.monotonic()-start,pp,dd,gap,r1,r2))
    if r2<1e-4 and dd>best:
        best=dd;saved=h.z.copy();np.save(name+'.npy',saved)
        np.save(name+".primal.npy",h.x); np.save(name+".rev.npy",f.rev); np.save(name+".slacks.npy",h.s)
    if best>185.288:break
    if pp<185.28750 and r1<1e-5 and abs(pp-dd)<1e-5:break
print(name,'best',best,dict(h.tm))
if saved is not None and best>185.28754:
    z=polish.improve(f,h,saved,4,1e-14)
    np.save(name+'.pol.npy',z)
    reduced.tocert(cfg,m,f,z,Path(name+'.cert.json.gz'),bits=42)
