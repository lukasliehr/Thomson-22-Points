"""Dyadic Legendre-coefficient support for the stationary three-point polynomial."""
from pathlib import Path
import math,sys,os
from fractions import Fraction as Q
import numpy as np
from poly import ROOT,gen,B,v,polynomial
sys.path.insert(0,str(ROOT/'sieve'))
from table import table
def domains():
 a,b,l=map(Q,('.475','.795','.334978'))
 res=[(a,b),(Q('.515'),b),(Q('.626'),b),(l,a)]
 for c in range(9):
    for h in range(c+1):
        u=c-h
        lo=Q(-1)
        if c:lo=max(2*u*a*a/(1+(u-1)*b)-1,2*(u*a+h*l)**2/(c*(1+(c-1)*b))-1)
        hi=Q('.115') if u==0 else Q('.435') if u==1 else a
        assert -1<=lo<hi
        res.append((lo,hi))
 return res
def generate():
    from table import chord,parts,bernstein
    tb,rows=table(9,5,domains())
    Path('basis.bin').write_bytes(bytes(tb))
    # Round down after exact Bernstein conversion on the same chord segments.
    extra=np.zeros((2001,49),dtype='i4')
    k=1
    vecs=[[math.floor(v.rational(B)*(1<<40))]*rows]
    for e in [0,1]:
        for c in ([2] if e else range(9)):
            for d in range(4,9):
                for f in range(d,9):
                    if c>d:continue
                    p=polynomial(e,c,d,f)
                    coeff=[Q(0)]*20
                    for j,r in enumerate(p):
                        for m in range(j+1):coeff[2*m+1]+=r*math.comb(j,m)*Q(-1,2)**m
                    idx=e*1000+c*100+d*10+f
                    for dom in range(4) if e else range(4+c*(c+1)//2,4+c*(c+1)//2+c+1):
                        l,h=domains()[dom]
                        a,b=Q(chord(h),10**9),Q(chord(l)+1,10**9)
                        assert b>a>0 and a*a<=2-2*h and b*b>=2-2*l
                        num=parts(bernstein(coeff,a,b,19),5)
                        den=parts(bernstein([0,1],a,b,19),5)
                        now=[(x*(1<<40))//y for xx,yy in zip(num,den,strict=True) for x,y in zip(xx,yy,strict=True)]
                        assert len(now)==rows
                        extra[idx,dom]=k;k+=1;vecs.append(now)
    assert rows==640 and len(vecs)==k and k<1000
    fields=np.array(vecs,'i8')
    assert np.max(abs(fields))<1<<45
    extra.tofile('index.bin')
    fields.tofile('poly.bin')
    print('PASS calibrated costs',rows,k,len(tb))
if __name__=='__main__':
 assert '--exact' in sys.argv
 gen()
 generate()
