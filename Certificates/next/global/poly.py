from pathlib import Path
from fractions import Fraction as R
import os,json,importlib.util,sys
ROOT=Path('../..').resolve()
os.environ['STUDY']=str(ROOT/'refs/study')
spec=importlib.util.spec_from_file_location('ver',ROOT/'spectral/verify.py')
v=importlib.util.module_from_spec(spec);spec.loader.exec_module(v)
s=v.Shares(ROOT/'spectral/finalxp.json')
if '--exact' in sys.argv:
 B=s.verify(Path('bern').resolve(),v.rat('.0000007'))
else:
 s.losses=[v.rat(line.strip().split()[-1]) for line in (ROOT/'spectral/replay.log').read_text().splitlines() if 'per-triple loss' in line]
 B=s.C*s.c-s.n*sum(s.Z)-v.TARGET
def polynomial(e,c,d,f):
 cc=s.pair(e,c,d,f,1);cc[2]+=R(1,1024**2)
 return [f*v.GRID**k for k,f in enumerate(cc)]
def gen():
 data={}
 for e in [0,1]:
    for c in ([2] if e else range(9)):
     for d in range(4,9):
      for f in range(d,9):
        if c<=d: data[e*1000+c*100+d*10+f]=[str(t) for t in polynomial(e,c,d,f)]
 Path('poly.json').write_text(json.dumps({'base':str(B),'table':data}))
 print('num',len(data),'B',B,float(v.rational(B)))
if __name__=='__main__':gen()
