from pathlib import Path
from fractions import Fraction as Q
import itertools,sys,os
root=Path(__file__).resolve().parents[3]
sys.path.insert(0,str(root/'finish'))
from profile import decode,isos
case=int(os.environ['RECORD'])
assert 0<=case<62
row=(root/'endgame/strong.g6').read_bytes()[case*41:(case+1)*41]
A=decode(row)
pairs=list(itertools.combinations(range(22),2))
group=list(isos(A,A))
def boxes(*args):
 a,b=Q('.475'),Q('.795')
 def pair(i,j):
    if (A[i]>>j)&1:return a,b
    c=(A[i]&A[j]).bit_count()
    lo=2*c*a*a/(1+(c-1)*b)-1
    return lo,Q('.115') if c==0 else Q('.435') if c==1 else Q('.470')
 return [pair(*e) for e in pairs]
def config(name,bounds,c=0,L=8,D=6):
    pb={f'{a},{b}':[str(lo),str(hi)] for (a,b),(lo,hi) in zip(pairs,bounds)}
    return dict(name=name,N=22,D=D,class_sizes=[1]*22,pair_bounds=pb,pair_extra={},zonal=L,minor_deg=max(L,D),box_products=False,reference=185.28753614930758)
