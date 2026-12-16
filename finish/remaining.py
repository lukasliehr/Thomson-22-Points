"""Profile both unresolved branches. Identification of the second trial is a diagnostic."""
from profile import *
import math
from fractions import Fraction as Q
def trial():
    X=[list(map(Q,l.split())) for l in (ROOT/'finish/second-start.txt').read_text().splitlines()]
    assert len(X)==22 and all(len(r)==3 for r in X)
    def dot(i,j):return sum(u*v for u,v in zip(X[i],X[j]))
    A=[0]*22
    energy=0.
    for i,j in P:
        x=dot(i,j);y=dot(i,i)*dot(j,j)
        energy+=1/math.sqrt(2-2*float(x)/math.sqrt(float(y)))
        if x>0 and x*x>=Q('.475')**2*y:
            A[i]|=1<<j;A[j]|=1<<i
    print('Second numerical trial energy (diagnostic only)',round(energy,11))
    return A
def show(path,other,ref):
    src=path.read_bytes()
    assert len(src)%41==0
    count=Counter(); hits=[]; raw=[]
    for r in range(len(src)//41):
        g=decode(src[r*41:r*41+41]);d=list(map(int.bit_count,g));count[d.count(4),max(d)]+=1
        if sorted(d)==[5]*12+[6]*10:
            for name,test in [('reference',ref),('second trial',other)]:
                t=next(isos(g,test),None)
                if t is not None:hits.append((name,r,t))
            raw.append(r)
    print(path.name,'size',len(src)//41,'sha256',hashlib.sha256(src).hexdigest())
    print('By (number of degree-four vertices, maximum completed degree)',sorted(count.items()))
    print('Only degrees 5 and 6',len(raw))
    print('Target matches (zero-based)',hits)
if __name__=='__main__':
    other=trial()
    target=[sum(b<<i for i,b in enumerate(row)) for row in json.loads((ROOT/'local'/'graph.json').read_text())['adjacency']]
    for path in (ROOT/'endgame/strong.g6',ROOT/'families/weak-open.g6'):
        if path.exists():show(path,other,target)
