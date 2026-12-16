"""Measure setup and a fixed count of interior-point steps on one mesh."""
import os,sys,time,resource
row,degree,profile,steps=sys.argv[1:]
os.environ.update(ROW=row,PROFILE=profile,ANGLE='0',DF='4',STYLE='0',OPENBLAS_NUM_THREADS='1',MKL_NUM_THREADS='1',OMP_NUM_THREADS='1')
from cases import Hybrid
from core import NT
from state import group,vertices,A
from mesh import selected
t0=time.monotonic()
M=Hybrid(int(degree),10);M.build();F=M.numerical();M.entry=[];M.tripledata.cache_clear();M.tri.clear();del M
H=NT(F)
def report(i):
    print(row,degree,profile,"group",len(group),"roots",len(selected(vertices,A,profile)),"core",len(F.core),"slots",H.tot,
          "step",i,"seconds",round(time.monotonic()-t0,3),"maxKiB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,"timings",dict(H.tm),flush=True)
report(0)
for i in range(int(steps)):
    H.iter();report(i+1)
