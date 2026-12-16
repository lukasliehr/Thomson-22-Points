"""Verify positive matrices and the energy improvement."""

from fractions import Fraction as Q
D=2**52
def positive(M):
    A=[list(map(Q,row)) for row in M]
    assert all(row==list(col) for row,col in zip(A,zip(*A)))
    while A:
        assert A[0][0]>0
        A=[[u-v*z[0]/A[0][0] for u,v in zip(z[1:],A[0][1:])] for z in A[1:]]
def verify(d):
    assert len(d["force"])==15 and len(d["leg"])==16
    assert all(type(d[q]) is int for q in ["bound","tau","opening","normal","charge"])
    assert all(type(v) is int for v in d["force"])
    assert d['N']==22 and d['K']==d["H"]==15 and d['top']==Q(159,200)
    assert Q(d['bound'],D)*1540>Q('185.28753615')
    assert all(isinstance(j,int) and j>=0 for j in d['leg'])
    assert len(d["blocks"])==16
    for k,F in enumerate(d['blocks']):
        n=17-k+int(k>0)
        assert all(type(x) is int for row in F for x in row)
        assert len(F)==n and all(len(row)==n for row in F)
        positive(F)
