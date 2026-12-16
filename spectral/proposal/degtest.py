from degree import *
from assess import Curves as Basic
import assess,json
assess.classes=pairclasses
class DC(Basic):
 def __init__(self,name,eta=.004,step=.47,samplegrid=750):
  super().__init__(name,eta,step,samplegrid)
  self.means=np.zeros(2048);self.val=np.zeros(2048)
  data=json.loads(Path(name).read_text()); scale=2**data["scale"]
  def gram(m):
   a=np.array(m)/scale
   return a@a.T
  self.aug=gram(data['augmented'])
  self.cls=list(map(gram,data['degree_psd']))
  self.neg=data['noncontact'][0]
 def load(self,v):
  zz,lo,a,b,h,gap,one,edge,samplegrid=self.raw
  e,c,d1,d2=details(v)
  d=d1+d2
  p=-Cheb(np.array([20-d+2*e+c,d-2*e-2*c,c])@h[e],domain=([-1,a] if e==0 else [lo,b]))
  self.means[v]=center(e,c,d)
  low=(a if d1==4 else lo) if e else -1
  hi=b if e else (.115 if c==0 else a)
  if c>0:low=max(low,2*c*max(0,lo)**2/(1+(c-1)*b)-1)
  t=np.linspace(low,hi,samplegrid)
  vals=p(t)
  slot=slice(self.neg,-4) if e else slice(0,self.neg)
  for di in (d1-8,d2-8):
   vals-=2*Cheb(self.aug[di,slot],domain=p.domain)(t)+self.aug[di,di]/(n-1)
  for l,M in enumerate(self.cls,1):
   vals-=2*Legendre.basis(l)(t)*M[d1-4,d2-4]+(M[d1-4,d1-4]+M[d2-4,d2-4])/(n-1)
  self.val[v]=np.min(vals)
  y=vals/self.eta-t*t
  ax=[]
  for l in range(len(t)):
   while len(ax)>1 and (y[l]-y[ax[-1]])*(t[ax[-1]]-t[ax[-2]]) <= (y[ax[-1]]-y[ax[-2]])*(t[l]-t[ax[-1]]): ax.pop()
   ax.append(l)
  t=t[ax][::-1]; y=y[ax][::-1]
  x=-.5*np.diff(y)/np.diff(t)
  q=np.r_[-1e5,np.repeat(x,2),1e5]
  tt=np.repeat(t,2); yy=np.repeat(y,2)
  self.ff[v]=(q-tt*self.step,tt,yy)
if __name__=='__main__':
 A=read_graphs("../../maps/sample7.g6",350)
 B=sample(100)
 d=A.sum(1)
 v=(d==7).sum(1)+(d==4).sum(1)
 for name in sys.argv[1:]:
  eta=.004 if name[-1].isalpha() else int(name[-3:])/1000
  h=DC(name+'.json',eta,.47,400)
  for aa in [A,B]:
   h0=h.eval(aa,18,prt=False); print(name,eta,np.round(np.percentile(h0,[1,50,99]),4),np.mean(h0>0))
   if aa is A:print('by V',[(k,round(float(np.mean(h0[v==k]>0)),2)) for k in range(min(v),max(v)+1)])
