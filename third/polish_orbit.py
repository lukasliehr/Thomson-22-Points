"""Refine a saved first-orbit dual estimate, separately from the live search."""
from pathlib import Path
import numpy as np
from cases import Hybrid
from core import NT
import polish,time
start=time.time()
B=Hybrid(12,10)
B.build()
f=B.numerical();B.entry=[]
h=NT(f)
def info(z,step):
    v=f.f0-z@f.b
    loss=np.sum(abs(f.c-f.A.T@z))
    print(step,'raw',v,'coefficient loss',loss,'estimate',v-loss,'wall',time.time()-start,flush=True)
    return v-loss
z=np.load('iterate.npy');s=info(z,0);best=z
for i in range(1,4):
    z=polish.improve(f,h,z.copy(),1,1e-14)
    v=info(z,i)
    if v>s:best=z;s=v
    if s>185.28756:break
np.save('w.pol.npy',best)
