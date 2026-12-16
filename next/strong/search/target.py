import support,config,reduced,json,sys,os
import numpy as np
from pathlib import Path
from itertools import combinations as choose


import theta_support as ts
from scipy.optimize import linprog
from config import group,A
name=sys.argv[1]
cfg=json.loads(Path(name+'.json').read_text())
assert cfg['pair_bounds']==config.config('seed',config.boxes())['pair_bounds']
if cfg.get('far_order'):os.environ['N22_FAR_ORDER']=str(cfg['far_order'])
else:os.environ.pop('N22_FAR_ORDER',None)
if Path(name+'.force').exists():
    import force
    force.install()
else:
    support.install()
m,f,h=reduced.build(cfg,config.group)
z=np.load(name+'.npy')
x=np.load(name+'.primal.npy')
v=f.full.y0+f.full.U@x[f.rev]
_,ps=f.recons(z)
target=ts.tables()[0].ravel()
high=min(cfg['D'],int(os.environ.get("N22_FIT_DEGREE","4")))>=6
basis=ts.higher if high else ts.exps
M=ts.matrix(basis);A1=M.astype(float)/ts.den**3
thetas={}
P=support.prices()
F=[t for t in m.triples if all(A[a]>>b&1 for a,b in choose(t,2))]
vtx=[i for i in range(22) if min(p[i] for p in group)==i]
wvals={x['deg']:ps[x['off']] for x in m.psd if x['kind']=='zonal' and x['deg']>=100}
for p,i in enumerate(vtx):
    orb=sorted(set(g[i] for g in group))
    raw=[]
    for t in F:
        for j in orb:
            if j in t:
                a=2-t.index(j)
                off=m.eq_by["T_"+"_".join(map(str,t))]["off"]
                for d in [1,-1]:
                    r=lambda e:tuple(e[((k-a)*d)%3] for k in range(3))
                    raw.append([v[off+m.rowid[r(e)]] for e in basis])
    obj=-np.mean(raw,0)
    for k,s in enumerate((-1,1)):
        old=P[str(100+2*p+k)]
        prior=np.r_[np.array(old)/ts.scale,np.zeros(len(basis)-len(old))]
        b=(s*target-338)/ts.U
        c=prior
        if wvals[100+2*p+k]>.0001:
            keep=np.arange(0,len(b),31)
            for it in range(12):
                d=.004 if high else .012
                sol=linprog(obj,A_ub=A1[keep],b_ub=b[keep],bounds=[(p-d,p+d) for p in prior],method="highs",options={"threads":1})
                if not sol.success:raise RuntimeError(sol.message)
                c=sol.x
                x2=A1@c-b
                if x2.max()<1e-7:break
                keep=np.unique(np.r_[keep,np.argsort(-x2)[:700]])
            rev=np.array([basis.index((i,k,j)) for i,j,k in basis])
            c=.5*(c+c[rev]); c[0]-=max(0,(A1@c-b).max())+1.e-7
            print('price',i,s,wvals[100+2*p+k], 'gain',obj@(prior-c)*wvals[100+2*p+k]*len(raw)/2/len(orb),flush=True)
        thetas[100+2*p+k]=np.rint(c*ts.scale).astype(int).tolist()
Path('seed.supports' if Path(name).is_absolute() else name+'.supports').write_text(json.dumps(thetas))
