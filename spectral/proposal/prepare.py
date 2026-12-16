"""Generate a private, numerics-only variant of the study's hist.py. See README."""
from pathlib import Path
import os,sys,subprocess
root=Path(os.environ.get("STUDY","../../refs/study")).resolve()
here=Path(__file__).resolve().parent
def read(n):return (root/n).read_text()
def wr(n,t):p=here/'work'/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(t)
for n in ("counts/dense.py","counts/search.py","special/export_hist.py"):
 t=read(n)
 if n.endswith('search.py'):
  t=t.replace('CAND={','CAND={22:185.287536150,').replace('[(self.a,self.b)]','[(self.low,self.b)]').replace('&(u<=v+1.e-10)&(v<=w+1.e-10)','&((j==2)|(u<=v+1.e-10))&((j==1)|(v<=w+1.e-10))')
 else:
  t=t.replace("(((-1,a),(a,b)),stc)", "(((-1,a),(float(raw['low']),b)),stc)").replace("out=dict(n=n,","out=dict(n=n,lower=str(float(raw['low'])),").replace("ep=enc(2.e-10),er=enc(3.e-9)","ep=enc(2.e-9),er=enc(5.e-8)").replace("if 'bins' in raw","if False and 'bins' in raw")
 wr(n,t)
t=read("counts/mine.cpp").replace('l=e?a:-1.','l=e?lower:-1.').replace('gam=*par++;','gam=*par++,lower=*par++;')
wr("counts/mine.cpp",t)
t=read("special/hist.py").replace('import search,dense','import search,dense').replace('  self.f=self.base','  self.base.low=a.low\n  self.f=self.base').replace('([-1,a.a],[a.a,a.b])','([-1,a.low],[a.a,a.b])').replace('range(8,13)','range(2*a.d[0],2*a.d[1]+1)').replace('35*e+7*(d-8)+c','512*e+16*d+c').replace('else: lo=max(lo,2*c*a.a*a.a/(1+(c-1)*a.b)-1)','else: lo=max(lo,2*c*max(0,a.low)**2/(1+(c-1)*a.b)-1)').replace('m.b,c,1.]','m.b,c,1.,m.low]').replace('good&=(grid[:,0]>=grid[:,1]-1.e-10)&(grid[:,1]>=grid[:,2]-1.e-10)','good&=((j==2)|(grid[:,0]>=grid[:,1]-1.e-10))&((j==1)|(grid[:,1]>=grid[:,2]-1.e-10))').replace('np.sort(np.cos(res.x))','np.cos(res.x)').replace('np.sort(np.cos(p0))','np.cos(p0)').replace('a.out+\'.npz\',x=x','a.out+\'.npz\',low=a.low,x=x')
t=t.replace('p=[m.grid(j,m.K+3) for j in range(4)]','p=[m.grid(j,m.K+3) for j in range(4)]\n  p[3]=p[3][p[3][:,1]>=m.a-1e-10]').replace('lo,hi=np.array(m.box(j)).T','lo,hi=np.array(m.box(j)).T\n  if j==3:lo[1:]=m.a')
wr('special/typedhist.py',t)
subprocess.run([sys.executable,'work/special/typedhist.py','setup'],check=True)
subprocess.run(['g++','-std=c++20','-O3','-march=native',str(root/'counts/ref/bern.cpp'),'-o','work/bern'],check=True)
