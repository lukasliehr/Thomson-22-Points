"""Re-verify the three-point witness once. For the second pass keep
separate convex lower bounds on the strong and weak parts of each edge."""
import importlib.util
from pathlib import Path
import math,sys,os
root=Path(__file__).resolve().parents[1]
spec=importlib.util.spec_from_file_location('proof',root/'spectral'/'verify.py')
v=importlib.util.module_from_spec(spec);spec.loader.exec_module(v)
s=v.Shares(root/'spectral'/'finalxp.json')
B=s.verify((root/'spectral/work/bern').resolve(),v.rat('.0000007'))
for e0 in map(int,sys.argv[1:]):
 base=math.floor(v.rational(B)*e0*v.UNIT)
 for kind in ['joint','strong','weak','full']:
  with open(kind+str(e0)+'.txt','w') as f:
   print(e0,base,file=f)
   for k in range(2048):
    e,z=divmod(k,1024); p,c=divmod(z,16); l,r=divmod(p,8)
    d1=l+4;d2=r+4
    if not (4<=d1<=d2<=10 and c<=d1-e and (not e or c==2)) or (not e and kind not in ('joint','full')) or (kind=='weak' and d1==4):
        print(k,0,file=f);continue
    a,b=s.box[e]
    if e and (d1==4 or kind in ('strong','full')):a=s.a
    if e and kind=='weak':b=s.a
    if c:a=max(a,2*c*s.low*s.low/(1+(c-1)*s.b)-1)
    if kind=='full' and not e and c:
        a=max(a,2*c*s.a*s.a/(1+(c-1)*s.b)-1);b=v.Q(47,100)
    if not e and c==1:b=v.Q(435,1000)
    if not c:b=v.Q(115,1000)
    coeff=s.pair(e,c,d1,d2,e0)
    hull=v.lower_support(coeff,math.floor(v.rational(a)*v.GRID), math.ceil(v.rational(b)*v.GRID))
    print(k,len(hull),file=f)
    for x,y in hull:print(x,y,file=f)
  print('Verified',kind,e0,flush=True)
