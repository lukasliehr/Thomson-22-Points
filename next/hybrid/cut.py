"""Rational endpoint checks for the weak diagonal inequalities."""
from fractions import Fraction as F
if not __debug__: raise RuntimeError("Run without -O")

def verify():
    L,A,B,H,R=map(F,(".334978",".475",".795",".817",".515"))
    q2=(1+A)/2
    assert q2<F(".859")**2
    assert q2/H**2-1<F(".325")**2
    assert (1-A)/2>F(".512")**2 and (1-L)/2<F(".577")**2
    # min s/q, min (1+s/q)/2 and max g
    assert (1+2*R/(1+A))/2>F(".849")
    assert 1-R**2/q2<F(".801")**2
    # min g for D>0
    assert (1-A)/2-(B-R)**2/(2*(1-A))>F(".433")**2
    assert F(".849")/(F(".801")*F("1.378"))>F(".75")
    assert 2*F(".859")*F(".325")/(2*(1-A)*F(".945"))<F(".60")
    k=1/(4*F(".849")*(2*(1-A))**2*F(".433")*F(".945"))
    assert k<F(".66")
    assert F(".66")*2*(B-R)**2<F(".104")
    print("PASS  Delaunay face cuts and separable rim-price bound")

if __name__=="__main__":verify()
