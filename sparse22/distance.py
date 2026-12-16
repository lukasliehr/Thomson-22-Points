"""A small-circle lower bound on distance to the reference, with Arb checks."""
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError('Assertions required')
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'continuation'))
from structure import graph, template, V, REF
from inverse import A, M, eye, pd, candidate, dot, cross


def discrepancy(t,u):
    return 4-2*(((1+t)*(1+u)).sqrt()+((1-t)*(1-u)).sqrt())


def verify():
    X=candidate()
    p,=[list(map(int,row.split('\t')[2].split())) for row in
        (ROOT/'fourth/labels/shared.tsv').read_text().splitlines()[1:] if int(row.split()[0])==REF]
    P=[X[p.index(i)] for i in V]
    face=template.orientation(graph(264))
    assert face[0,3]==4 and face[15,8]==7
    Z=M([P[i] for i in (0,3,4)])
    assert Z.det()<0
    pd(Z.transpose()*Z-eye(3)*A('.034'))
    Q=[P[i] for i in (8,15,7,16)]
    assert M([[a-b for a,b in zip(row,Q[3])] for row in Q[:3]]).det()<0
    # Upper-bound the scalar products with four unit vectors on an
    # arbitrary common circle, allowing the plane height to vary freely.
    k=list(map(A,['1.1244','1.1244','.8754','.8632']))
    L=A('.025319')
    C=8-sum(v+1/v for v in k)
    B=eye(3)*(C-L)
    for v,row in zip(k,Q,strict=True):
        x=M([row])
        B+=x.transpose()*x*(1/v)
    s=M([[sum(row[j] for row in Q) for j in range(3)]])
    pd(B-s.transpose()*s*(1/sum(k)))
    a=A('.475')
    for i,j in [(3,11),(7,16)]:
        t=dot(P[i],P[j])
        assert t>a and discrepancy(t,a)>A('.007259')
    t=dot(P[8],P[15])
    assert t<a and discrepancy(t,a)>A('.019213')
    rho=A(22)/3
    for v,r in [('.025319','.4305'),('.032578','.4882'),('.033731','.4967')]:
        D=A(v)
        assert D<A('.034') and rho*D-D*D/2>A(r)**2
    print('PASS squared distance to coplanarity > .025319.')
    print('PASS Gram distances > .4305 (B), .4882 (A and B), .4967 (A).')


if __name__=='__main__':
    verify()
