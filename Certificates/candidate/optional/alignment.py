"""Gram-radius to coordinatewise product estimates after orthogonal alignment."""
from fractions import Fraction as Q
import sys
sys.dont_write_bytecode=True
import config
if not __debug__: raise RuntimeError("Run without -O")

def verify(radius=Q('.665'),width=Q('.35')):
    pts=[list(map(int,line.split())) for line in (config.case/'reference.txt').read_text().splitlines()]
    assert len(pts)==22 and all(len(r)==3 for r in pts)
    rho=Q('7.33')
    R=[[sum(Q(x[i]*x[j],sum(t*t for t in x)) for x in pts) for j in range(3)] for i in range(3)]
    for i in range(3):
        assert R[i][i]>rho+sum(abs(R[i][j]) for j in range(3) if j!=i)
    # The first estimate puts D in the increasing range. The second test
    # bounds D strictly below w²/2, giving max absolute product error < w.
    Dmax=3*radius**2/rho
    w=width-Q(1,10**9)
    assert w>0 and max(Dmax,w*w/2)<rho
    assert radius**2<rho*w*w/2-w**4/8
    print('PASS  Gram radius',radius,'implies rounded product halfwidth',width)
if __name__=="__main__":
    verify()
    verify(Q('.45'),Q('.24'))
