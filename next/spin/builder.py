"""Generate the search model from the conditional face basis."""
from pathlib import Path
S=Path(__file__).resolve().parent
O=S/'../candidate/search'
f=(O/'state.py').read_text()
a=f.index("S=Path")
b=f.index("def move",a)
f=f[:a]+'''from preamble import adj,GID,ori
N=22
V=range(N)
A=[[adj[i]>>j&1 for j in V] for i in V]
pairs=list(choose(V,2))
group=[tuple(V)]
edge=lambda i,j:(i,j) if i<j else (j,i)
deg=[sum(a) for a in A]
neigh={e:[k for k in V if A[e[0]][k] and A[e[1]][k]] for e in pairs}
active={e for e in pairs if A[e[0]][e[1]]}
assert len(active)==60
def select(t):
    return sum(e in active for e in choose(t,2))>=2
'''+f[b:]
f=f.replace('rep(t) for t in choose(V,3)','rep(t) for t in choose(V,3) if select(t)')
a=f.index('    if len(C)==1:')
b=f.index('# A scalar',a)
f=f[:a]+'''    k=len(C)
    return 2*k*l*l/(1+(k-1)*b)-1,Q(435,1000) if k==1 else a
'''+f[b:]
f=f.replace('if i==j:continue','if i==j or not A[i][j]:continue')
f=f.replace('for i,j in itertools.permutations(range(3),2):','for i,j in itertools.permutations(range(3),2):')
(S/'spstate.py').write_text(f)
q=(O/'cases.py').read_text().replace('import state as s','import spstate as s').replace('from state import *','from spstate import *')
q=q.replace('ACTIVE=set(ORD[max(CASE-1,0):])','ACTIVE={e for e in E0 if min(deg[i] for i in e)>4}').replace('v*Q(24,mult','v*Q(1,mult')
q=q.replace('self.simple();self.zonal();self.roots();self.minors()','self.simple();self.zonal();self.spin();self.minors()')
(S/'spfaces.py').write_text(q)
f=(O/'launch.py').read_text().replace('from cases import Hybrid','from spin import Spin as Hybrid').replace('L=10','L=int(os.getenv("ZONAL","8"))').replace('name=os.getenv("TAG","weak12")','name=os.getenv("TAG",os.environ["REC"])')
f=f.replace('*(round(h.x[v],6) for v in M.O.values())','sum(h.x[v] for v in M.O.values())').replace('h=NT(f)','if os.getenv("EST"):sys.exit(0)\nh=NT(f)').replace('report("best",best,dict(h.tm))','report("best",best,dict(h.tm),time.process_time())\nif best<185.2874:sys.exit(0)')
(S/'launch.py').write_text(f)
