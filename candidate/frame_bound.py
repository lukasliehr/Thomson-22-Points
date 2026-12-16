"""Frame bound for any 22-point tuple on the two-sphere with energy at most U."""
from fractions import Fraction as Q
from math import comb
if not __debug__:
    raise RuntimeError("Run without -O")

U=Q("185.287536150")
L,H=Q("6.85"),Q("7.82")
A=[8826299058,6570489440,4565579951,2919124769,1676405256,827942729,
   321474885,77136410,0,0,15413265,20249395,13345809,4505312]
def positive(b,depth=0):
    """Prove nonnegativity from exact Bernstein coefficients on [0,1]."""
    if min(b)>=0:
        return 1
    assert b[0]>=0 and b[-1]>=0 and depth<60
    a=[];c=[]
    while b:
        a.append(b[0])
        c.append(b[-1])
        b=[(v+w)/2 for v,w in zip(b,b[1:])]
    return positive(a,depth+1)+positive(c[::-1],depth+1)
def verify():
    """Use s=chord/2 in [0,1]. Verify 2s h(1-2s²)≤1."""
    al=[Q(a,10**10) for a in A]
    assert min(al[1:])>=0
    d=2*len(al)-1
    p=[Q(1)]+[Q(0)]*d
    u,v=[Q(0)]*(d+1),p.copy()
    for j,h in enumerate(al):
        for k in range(d):
            p[k+1]-=2*h*v[k]
        u,v=v,[((2*j+1)*(v[k]-(2*v[k-2] if k>=2 else 0))-j*u[k])/(j+1) for k in range(d+1)]
    b=[sum(p[k]*comb(i,k)/comb(d,k) for k in range(i+1)) for i in range(d+1)]
    leaves=positive(b)
    B=231*al[0]-11*sum(al[1:])
    dev2=Q(8,9)*(U-B)/al[2]
    rad=min(H-Q(22,3),Q(22,3)-L)
    assert 0<dev2<rad*rad and rad>0
    print('PASS  Legendre bound',B,'Bernstein leaves',leaves,'frame',L,H)
    return B
if __name__=="__main__": verify()
