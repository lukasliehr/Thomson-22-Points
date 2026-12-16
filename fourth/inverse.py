"""One fixed measurement map and a quantified exclusion near its reference value."""
import sys,json
from atlas import STEPS,PAIRS,V,graph,edge,HERE,ROOT,REF,read,source,orientation
if not __debug__:raise RuntimeError('Assertions required')
sys.path.insert(0,str(ROOT/'local'))
sys.path.insert(1,str(ROOT/'finish'))
from prove import root,eye,pd,A,M
from profile import isos,decode
import mesh
def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))
def cross(x,y):
    return [x[i-2]*y[i-1]-x[i-1]*y[i-2] for i in range(3)]
def pairs():
    return [(4,5)]+[edge(v,j) for v,a,b in STEPS for j in (a,b)]
def values(X):
    return [dot(X[i],X[j]) for i,j in pairs()]
def rebuild(Y):
    # Arb interval reconstruction. A wide interval can require subdivision.
    Y=list(Y)
    assert len(Y)==41
    t=Y[0]
    assert 1-t*t>0
    X=[None]*22
    X[4]=[A(1),A(0),A(0)];X[5]=[t,(1-t*t).sqrt(),A(0)]
    for k,(v,a,b) in enumerate(STEPS):
        u,w=Y[2*k+1:2*k+3]
        x=X[a];y=X[b]
        t=dot(x,y)
        d=1-t*t
        z=d-u*u-w*w+2*t*u*w
        assert d>0 and z>0
        X[v]=[((u-t*w)*i+(w-t*u)*j+z.sqrt()*l)/d for i,j,l in zip(x,y,cross(x,y))]
    return X
def candidate():
    X=root()
    R=json.loads((ROOT/'local/graph.json').read_text())['adjacency']
    p=next(isos(decode(mesh.original()[REF*41:REF*41+41]),[sum(v<<j for j,v in enumerate(r)) for r in R]))
    r,=[list(map(int,line.split('\t')[2].split())) for line in (HERE/'labels/shared.tsv').read_text().splitlines()[1:] if int(line.split('\t')[0])==REF]
    E=graph(REF,r);orientation(E)
    assert E=={(i,j) for i,j in PAIRS if R[p[r[i]]][p[r[j]]]}
    X=[X[p[j]] for j in r]
    if dot(X[0],cross(X[4],X[5]))<0:X=[[-r[0],r[1],r[2]] for r in X]
    assert all(dot(X[v],cross(X[a],X[b]))>A('.3') for v,a,b in STEPS)
    return X
def operator(X):
    J=M(66,66)
    for k,(i,j) in enumerate(pairs()):
        for a in range(3):
            J[k,3*i+a]=X[j][a]
            J[k,3*j+a]=X[i][a]
    for i in V:
        for a in range(3):
            J[41+i,3*i+a]=X[i][a]
            J[63+(a+1)%3,3*i+a]=X[i][(a+2)%3]
            J[63+(a+2)%3,3*i+a]=-X[i][(a+1)%3]
    return J
def main():
    X=candidate()
    Z=rebuild(values(X))
    assert all(abs(dot(X[i],X[j])-dot(Z[i],Z[j]))<A('1e-75') for i,j in PAIRS)
    print('PASS 41 measurements recover all 231 reference products to < 1e-75')
    J=operator(X)
    B=J.inv()
    pd(eye(66)*A(17)**2-B.transpose()*B)
    r=A('.0415');eta=A('.02078');rt=A(2).sqrt()
    assert eta+17*r*r/rt<r and rt*17*r<1
    assert 17*A('.00122')<eta
    assert 3*r<A('.3') and A('.57735')-rt*r>A('.475') and A('.29443')+rt*r<A('.475')
    print('PASS inverse norm <17 and invariant ball at radius .0415')
    print('Required measurement separation >.00122 and inverse-weighted separation >.02078')
if __name__=='__main__':main()
