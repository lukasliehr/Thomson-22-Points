"""N22 adaptation of N18/innerwork/curves.py using refs/study/counts."""
from pathlib import Path
from fractions import Fraction as R
import os,sys,json,math
if not __debug__:raise RuntimeError('Assertions required')
base=Path(os.environ.get('STUDY','../refs/study')).resolve()
sys.path.insert(0,str(base/'counts'))
from verify import Face, Q, X,Y,Z, rat, eval_cheb, test_box
import check_faces
from check_stats import gram
from flint import fmpq_poly
N=22
C=1540
TARGET=Q(185287536150,10**9)
GRID=1<<10
UNIT=1<<38
def polyval(x,c):
 u,v=fmpq_poly([1]),x
 y=u*0
 for a in c:
  y+=a*u
  u,v=v,2*x*v-u
 return y
def rational(q):
 return R(int(q.numerator),int(q.denominator))
class Shares(Face):
 def __init__(self,path):
  raw=json.loads(path.read_text())
  self.n=N;self.C=C;self.dmax=10
  assert raw['n']==N
  self.a,self.low,self.b,self.h=map(rat,[raw[k] for k in ['theta','lower','cap','h']])
  assert (self.a,self.low,self.b,self.h)==(Q(475,1000),Q(334978,1000000),Q(795,1000),Q(817,1000))
  assert self.low==2*self.h**2-1
  self.box=check_faces.BOX=[(Q(-1),self.a),(self.low,self.b)]
  check_faces.Face.__init__(self,path)
  assert len(self.U)==len(self.st)==2 and not self.factors and not any(self.linear)
  self.unit=2**raw['scale']
  self.share=[[[Q(v,self.unit) for v in q] for q in slot] for slot in raw['shares']]
  assert len(self.share)==2 and all(len(slot)==3 and all(len(row)==8 for row in slot) for slot in self.share)
  d0=len(self.F[0])
  self.aug=gram(raw['augmented'],d0+4,self.unit)
  assert all(self.F[0][i][j]==self.aug[i][j] for i in range(d0) for j in range(d0))
  self.extra=[gram(g,4,self.unit) for g in raw['degree_psd']]
  assert 0<=len(self.extra)<=12
 def verify(self,exe,slack):
  self.losses=[]
  for j in range(4):
   p,det=self.polynomial(j)
   for i,t in enumerate((X,Y,Z)):
    e=int(i>=3-j)
    p+=eval_cheb(2*t-1,self.share[e][j-e])
   if j==3:
    alpha=(self.a-self.low)/(self.b-self.low)
    p=p.compose(X,alpha+(1-alpha)*Y,alpha+(1-alpha)*Z)
    z=1-self.h**2
    u,v,w=[a+(self.b-a)*t-self.h**2 for a,t in zip((self.low,self.a,self.a),(X,Y,Z))]
    det=z**3+2*u*v*w-z*(u*u+v*v+w*w)
   eps,n=test_box([j],p+slack,det,exe)
   self.losses.append(slack+eps)
   print("edges",j,"subdivisions",n,"per-triple loss",eps+slack,flush=True)
  return self.C*self.c-self.n*sum(self.Z)-TARGET
 def pair(self,e,c,d1,d2,inv_eta):
  """Power coefficients of p_v(t)/eta - t^2, evaluated at t=u / GRID."""
  d=d1+d2
  cnt=[20-d+2*e+c,d-2*e-2*c,c]
  assert min(cnt)>=0
  l,r=self.box[e]
  t=fmpq_poly([0,Q(1,GRID)])
  x=(2*t-l-r)/(r-l)
  p=-sum(m*polyval(x,b) for m,b in zip(cnt,self.share[e]))
  p-=sum(m*self.losses[e+r]/3 for r,m in enumerate(cnt))
  col=range(self.neg[0],len(self.F[0])) if e else range(self.neg[0])
  for di in (min(7,d1)-4,min(7,d2)-4):
   u=self.aug[len(self.F[0])+di]
   p-=2*polyval(x,[u[k] for k in col])+u[len(self.F[0])+di]/21
  a,b=fmpq_poly([1]),t
  for k,M in enumerate(self.extra,1):
   i,j=min(7,d1)-4,min(7,d2)-4
   p-=2*M[i][j]*b+(M[i][i]+M[j][j])/21
   a,b=b,((2*k+1)*t*b-k*a)/(k+1)
  q=inv_eta*p-t*t
  return [rational(q[i]) for i in range(max(q.degree()+1,3))]
def lower_support(p, left, right):
    """Prove by integer Bernstein coefficients a linear minorant on each grid cell."""
    D = len(p)-1
    den = math.lcm(*(x.denominator for x in p))
    coeff = [int(x*den)*UNIT for x in p]
    den *= math.factorial(D)
    trans = [[math.comb(k,j)*math.factorial(j)*math.factorial(D-j)
              for j in range(k+1)] for k in range(D+1)]
    values = {}
    for u in range(left, right):
        # q((u+s)/GRID) as a polynomial in s, before dividing by the common denominator
        power = [sum(math.comb(i,j)*coeff[i]*u**(i-j) for i in range(j,D+1))
                 for j in range(D+1)]
        bern = [sum(x*y for x,y in zip(row,power))//den for row in trans]
        adjust = min(v - ((D-k)*bern[0]+k*bern[D]+D-1)//D for k,v in enumerate(bern))
        for i,v in ((u,bern[0]+adjust), (u+1,bern[D]+adjust)):
            values[i] = min(v,values.get(i,v))
    hull = []
    for t,q in values.items():
        while len(hull) >= 2:
            x,y = hull[-2]
            u,v = hull[-1]
            if (v-y)*(t-u) < (q-v)*(u-x):
                break
            hull.pop()
        hull.append((t,q))
    assert len(hull) >= 2 and hull[0][0] == left and hull[-1][0] == right
    return hull


def generate(s,B,out,inv_eta):
 assert type(inv_eta) is int and 10<=inv_eta<=1000
 base=math.floor(rational(B)*inv_eta*UNIT)
 print('verified base',B,'normalized',base,flush=True)
 with out.open('w') as f:
  print(inv_eta,base,file=f)
  total=0
  for v in range(2048):
   e,z=divmod(v,1024)
   p,c=divmod(z,16)
   d1,d2=divmod(p,8)
   d1+=4;d2+=4
   if not (4<=d1<=d2<=10 and c<=d1-e and (not e or c==2)):
    print(v,0,file=f);continue
   lo,hi=s.box[e]
   if e and d1==4:lo=s.a
   if c:lo=max(lo,2*c*s.low*s.low/(1+(c-1)*s.b)-1)
   else:hi=Q(115,1000)
   coeff=s.pair(e,c,d1,d2,inv_eta)
   hull=lower_support(coeff,math.floor(rational(lo)*GRID),math.ceil(rational(hi)*GRID))
   print(v,len(hull),file=f)
   for x,y in hull:print(x,y,file=f)
   total+=len(hull)
 print('PASS lower support vertices',total,flush=True)
if __name__=='__main__':
 args=sys.argv
 if len(args)==4:args.append('0.0000005')
 assert len(args)>=5 and len(args)%2==1
 slack=rat(args[4])
 assert slack>0
 s=Shares(Path(args[1]))
 B=s.verify(Path('work/bern').resolve(),slack)
 generate(s,B,Path(args[2]),int(args[3]))
 for i in range(5,len(args),2):
  generate(s,B,Path(args[i]),int(args[i+1]))
