"""Scalar inequalities for the ring comparison. Run with python-flint and assertions."""
from fractions import Fraction as Q
from flint import arb,ctx
from itertools import product
if not __debug__:raise RuntimeError('Assertions required')
a,b,h,l,r,s=map(Q,('.475','.795','.817','.334978','.515','.626'))
assert l==2*h*h-1
q=Q('.86');v=Q('.274');g=Q('.43')
assert (1+a)/2<q*q
assert (b-r)**2<(2-2*a)*v*v
assert 1-(1+a)/2-v*v>g*g
assert 2*q*v**4/(4*(2*h)*(2*g)**2)<Q(1,256)
print('Delaunay slack below 1/256.')
ctx.prec=160
def exact(z):return arb(z.numerator)/z.denominator
def corner(t,u,w):
    y=exact(t-u*w)/exact((1-u*u)*(1-w*w)).sqrt()
    assert y>-1 and y<1
    return y.acos()
for u,w in product([r,b],repeat=2):
    val=corner(b,u,w)+2*corner(a,r,s)+2*corner(a,s,s)-2*arb.pi()
    assert val>0
    print('Degree 5, four quadrilaterals, corners',u,w,'angular excess',val)
val=5*corner(a,s,s)-2*arb.pi()
assert val>0
print('Degree 5, five quadrilaterals, angular excess',val)
assert r+b<1+l and 2*b>1+a
for x in [l,a]:
    for u,w in [(r,r),(r,b),(b,1+x-b)]:
        cap=(u+w)**2/(1+x)+(u-w)**2/(1-x)-1
        assert cap<=Q(9,32)+Q(15,32)*x
assert 2*h*h-4*l+(1-h*h)/8<=Q(19,512)
print('Opposite diagonal and both incident-face estimates verified.')
