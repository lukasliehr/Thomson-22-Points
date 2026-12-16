"""Scalar arithmetic for the completion lemma. All comparisons over Q."""
from fractions import Fraction as Q
from itertools import product
if not __debug__: raise RuntimeError("Enable assertions")
a,b,h=map(Q,('.475','.795','.817'))
p=(1+a)/2
l=2*h*h-1
assert l==Q('.334978') and 0<l<a<b<h and 1>p>h*h
assert 1+2*a>3*b*b
# arccos(h/sqrt(p))+arccos(b/sqrt(p)) > arccos(h)
assert b>p and (p-h*h)*(p-b*b)>h*h*(b-p)**2
# Center across a boundary side.
assert p>Q('.858')**2 and b*b/p<Q('.927')**2
assert 0<2*b-1-a and (2*b-1-a)**2<4*(1-b)*Q('.128')**2
assert 1-Q('.927')**2-Q('.128')**2>Q('.35')**2
assert (Q('.927')-Q('.858'))/Q('.35')<Q('.20')
assert p>h*h*(1+Q('.20')**2)
# No two vertices inside a short triangle.
r=(b*b-l)/(1-l)
assert Q(1,3)<r<Q(1,2)
assert l+(1-l)*(r*r+2*r*(1-2*r))>b**3
# Minimum angular gaps at the contact neighbors.
z=1-2*(a/(1+a))**2
assert z>0
for u,v in product((a,b),repeat=2):
    assert (b-u*v)**2<z*z*(1-u*u)*(1-v*v)
print('PASS covering transfer, plane heights, no separating triangles and degree cap 10')
