"""Numerical proposals only. Restriction to selected label sets."""
import os
import runpy
import sys
import json
from pathlib import Path
import mesh
ROOT = Path(__file__).resolve().parents[1]
known = json.loads((ROOT/'continuation/restrictions.json').read_text())[os.environ['ROW']]
parse_pairs=lambda s:{tuple(map(int,x.split('-'))) for x in s.split(',') if x}
orig_group=mesh.group_of
weak_fixed=parse_pairs(os.getenv('REQ',''))
strong_fixed=parse_pairs(os.getenv('BAN',''))
bans=strong_fixed.copy()
if os.getenv('MASK'):
    common=parse_pairs(os.environ['MASK'])
else:
    common=set()
def stabilize(A):
    G=orig_group(A)
    return [g for g in G if all({mesh.move(e,g) for e in S}==S for S in (weak_fixed,strong_fixed,common))]
mesh.group_of=stabilize
import cases
import state
from condition import *
import full
priors=set(tuple(e) for e in known['strong'])
assert weak_fixed<=E0 and strong_fixed<=E0
assert not weak_fixed.intersection(strong_fixed|priors)
for i,j in weak_fixed:
    for k in neigh[i,j]:strong_fixed.update((edge(i,k),edge(j,k)))
    for a0,b0 in [(i,j),(j,i)]:
        if deg[a0]==5:strong_fixed.update(edge(a0,k) for k in V if k!=b0 and A[a0][k])
assert not weak_fixed.intersection(strong_fixed|priors)
prior=sorted(set(rep(e) for e in (priors|strong_fixed)))
cases.ACTIVE.difference_update(prior)
all_triples = state.triples
state.triples = [t for t in all_triples if sum(e in cases.E0 for e in choose(t, 2)) >= 2]
assert state.PROFILE == 'spokes'

class Fixed(Split):
    def simple(self):
        super().simple()
        # With one eligible edge the count lower bound and the upper bound
        # on its mass imply equality. Drop the former during proposal only
        # to keep a strictly feasible relaxation. The fixed-edge price
        # still applies, and the exporter zeros the skipped multiplier.
        if os.getenv('RELAX_COUNT')=='1':
            assert weak_fixed and self.blocks[0][:3]==(1,0,('count',1))
            self.entry[0]=unit()
        if weak_fixed:
            p=float(os.getenv('PRICE','.1'))
            for e in weak_fixed:addto(self.c,sub(unit(),unit(self.O[rep(e)])),p)
        if common:
            p=float(os.getenv('MASKPRICE','.05'))
            R=unit(c=int(os.getenv('NEED','1')))
            for e in common:addto(R,unit(self.O[rep(e)]),-1)
            addto(self.c,R,p)

full.Full=Fixed
print('Group size',len(group),'req',weak_fixed,'prior',prior,'eligible',sorted(ACTIVE),flush=True)
if os.getenv('START_FROM'):
    # Numerical warm start for a new price on the same labels and blocks.
    # Restore a strictly positive slack matrix in each block. This step
    # makes no claim about feasibility of the primal or dual vector.
    import numpy as np
    from core import mat,svec
    source=os.environ['START_FROM']
    init=Fixed(int(os.environ['D']),10)
    init.build()
    f0=init.numerical()
    x=np.load(source+'.primal.npy')
    z=np.load(source+'.npy')
    s=f0.A@x+f0.b
    assert z.shape==s.shape
    if os.getenv('START_PRICE'):
        # A Gram block on the all-strong part of either incident face
        # has first entry 1-m_e when the other two sides are strong.
        # Its diagonal can absorb a price increase without introducing
        # a new dual residual. Only a new exact check can accept a bound.
        delta=float(os.environ['PRICE'])-float(os.environ['START_PRICE'])
        assert delta>=0
        for e in weak_fixed:
            target=sub(unit(),unit(init.O[rep(e)]))
            places=[off for n,off,kind,loc in init.blocks if init.entry[off]==target]
            assert places
            z[places]+=delta/len(places)
        print('Lifted price',delta,'dual residual',np.linalg.norm(f0.A.T@z-f0.c))
    for n,ix in f0.groups.items():
        for array in (s,z):
            block=mat(array[ix],n)
            lo=np.linalg.eigvalsh(block)[:,0]
            pad=np.maximum(0,float(os.getenv('PAD','1e-12'))-lo)
            array[ix]=svec(block+pad[:,None,None]*np.eye(n))
    np.savez(os.environ['TAG']+'.snapshot.npz',step=0,s=s,z=z,x=x,best=-1e30,score=-1e30)
    os.environ['RESUME']='1'
    del init,f0
if os.getenv('REFINE')=='1':
    import numpy as np
    from core import NT
    import polish
    tag=os.environ['TAG']
    M=Fixed(int(os.environ['D']),10)
    M.build()
    problem=M.numerical()
    z=polish.improve(problem,NT(problem),np.load(tag+'.npy'),
                     int(os.getenv('REFINE_STEPS','2')),float(os.getenv('RIDGE','1e-14')))
    print('Post-repair estimate',problem.f0-z@problem.b-np.sum(abs(problem.c-problem.A.T@z)))
    np.save(tag+'.pol.npy',z)
elif os.getenv('REUSE')!='1':
    runpy.run_path(str(ROOT/'third/fhl.py'))
from export import pack
pack(Fixed(int(os.environ['D']),10),all_triples,state.triples,HSET,weak_fixed,bans,common,prior)
