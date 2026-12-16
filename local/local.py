"""Arb matrix helpers adapted from the Worldstream study."""
from flint import arb as A, arb_mat as M, ctx
from itertools import combinations

ctx.prec=420
if not __debug__: raise RuntimeError('Assertions must be enabled')

def eye(n):
    m=M(n,n)
    for i in range(n): m[i,i]=1
    return m

def pd(B):
    # LDL^T on the symmetric matrix enclosed by the lower triangle.
    n=B.nrows()
    assert n==B.ncols()
    v=B.tolist()
    for i in range(n):
        diag=v[i][i]
        assert diag>0,('not verified PD',n,i,diag)
        for j in range(i+1,n):
            c=v[j][i]/diag
            for k in range(i+1,j+1): v[j][k]-=c*v[k][i]

def normed(Z):
    rows=[]
    for z in Z:
        r=sum(v*v for v in z).sqrt()
        assert r>0
        rows.append([v/r for v in z])
    return rows

def derivatives(x,cubic):
    n=len(x); m=3*n; I=eye(m)
    U=M(n,m); R=M(3,m); H=M(m,m); g=M(m,1); E=A(0)
    if cubic: C=[M(m,m) for _ in range(m)]
    for i,row in enumerate(x):
        for j in range(3):
            U[i,3*i+j]=row[j]
            R[(j+1)%3,3*i+j]=row[(j+2)%3]
            R[(j+2)%3,3*i+j]=-row[(j+1)%3]
    J=I-U.transpose()*U
    maxb=A(0)
    for i,j in combinations(range(n),2):
        s=sum(x[i][k]*x[j][k] for k in range(3))
        r2=2-2*s
        assert r2>A('0.38')
        v=1/r2.sqrt(); E+=v
        a=v/r2; b=a/r2; f=b/r2
        maxb=max(maxb,b.upper())
        w=list(range(3*i,3*i+3))+list(range(3*j,3*j+3))
        L=x[j]+x[i]
        for k,l in enumerate(w):
            g[l,0]+=a*(L[k]-s*x[l//3][l%3])
            H[l,l]-=a*s/2
            H[l,w[(k+3)%6]]+=a/2
            for p,q in enumerate(w): H[l,q]+=3*b*L[k]*L[p]/2
            if cubic:
                for p,q in enumerate(w):
                    C[l][q,w[(p+3)%6]]+=3*b*L[k]/2
                    for t,z in enumerate(w):
                        C[l][q,z]+=5*f*L[k]*L[p]*L[t]/2
    rot=R.transpose()*R; rad=U.transpose()*U
    tangent=J*H*J
    if not cubic: return E,g,tangent+rot+rad
    # T(d) -= sum_i ||d_i||^2 (U H J d)_i
    cross=U*H*J
    for i in range(m):
        for j in range(m): C[i][j,j]-=cross[j//3,i]
    # The last two indices were already symmetric.
    tensors=[M(m,m,[(C[i][j,k]+C[j][i,k]+C[k][i,j])/3
                   for j in range(m) for k in range(m)]) for i in range(m)]
    return tangent,rot,rad,U*H*U.transpose(),tensors,maxb

