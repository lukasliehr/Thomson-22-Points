"""Verify the comparison around the specified nearly coplanar center."""
import itertools
import lzma
from pathlib import Path
import struct
import subprocess
import tempfile

from flint import arb as A, arb_mat as Mat, ctx
from envelope import check as envelope

if not __debug__:
    raise RuntimeError("Enable assertions")

ROOT = Path(__file__).resolve().parent
ctx.prec = 180
n,m = 66,2277
r = A('.34')
price = A('.11841879714576552')
reserve = A('.0007')
gamma,mu,kappa = map(A,['.62','4.96','1.99'])
I = range(22)
D = range(3)
B = (8,15,7,16)


def plus(*args):
    out={}
    for p in args:
        for i,v in p.items():
            out[i]=out.get(i,0)+v
    return out


def times(*args):
    out={():A(1)}
    for p in args:
        if not isinstance(p,dict): p={():p}
        t={}
        for i,v in out.items():
            for j,u in p.items():
                k=tuple(sorted(i+j))
                t[k]=t.get(k,0)+v*u
        out=t
    return out


def coord(i,j):
    return {(3*i+j,):A(1)}


def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))


def det_terms(X):
    f={}
    for p in itertools.permutations(D):
        s=(-1)**sum(i>j for i,j in itertools.combinations(p,2))
        a=[plus(times(X[i][k]-X[16][k]),coord(i,k),times(-1,coord(16,k)))
           for i,k in zip(B[:3],p)]
        f=plus(f,times(s,*a))
    return [{i:v for i,v in f.items() if len(i)==j} for j in range(4)]


def center():
    Z=Mat([[A(s) for s in row.split()] for row in (ROOT/'center.txt').read_text().splitlines()])
    assert Z.nrows()==22 and Z.ncols()==3
    X=[[v/dot(row,row).sqrt() for v in row] for row in Z.tolist()]
    C=Mat([X[i] for i in B[:3]])
    assert C.det()>0
    M=C*C.transpose()
    for i in D: M[i,i]-=r*r
    assert M[0,0]>0 and M[0,0]*M[1,1]>M[0,1]**2 and M.det()>0
    Y=Mat(X)
    M=Y.transpose()*Y
    for i in D: M[i,i]-=A('7.3179')
    assert M[0,0]>0 and M[0,0]*M[1,1]>M[0,1]**2 and M.det()>0
    return X


def target(X):
    # The independent coordinates are x=(Y-X)/r.
    s=[plus(*(times(coord(i,k),coord(i,k)) for k in D)) for i in I]
    S=plus(*s)
    f0,f1,f2,f3=det_terms(X)
    T=dot(X[8],X[15])
    den=A('.475')-T+r*r/2
    assert den>0
    v=times(1/den,plus(*(times(X[i][k],coord(j,k)) for i,j in ((8,15),(15,8)) for k in D)))
    poly=times(-price,plus(f2,times(r,f3),times(-1,v,plus(f1,times(r,f2),times(r*r,f3)))))
    grad=times(-price,f1)
    E=-price*f0[()]
    for i,j in itertools.combinations(I,2):
        t=dot(X[i],X[j])
        assert t<A('.732')
        b=1/(2-2*t).sqrt()
        E+=b
        a=times(b*b,plus(*(times(X[g][k],coord(h,k)) for g,h in ((i,j),(j,i)) for k in D)))
        q=times(b*b,plus(*(times(coord(i,k),coord(j,k)) for k in D)))
        grad=plus(grad,times(b,a))
        p=plus(q,times(A('1.5'),a,a),times(3*r,a,q),times(A('2.5')*r,a,a,a),
               times(gamma*r*r,q,q),times(mu*r*r,a,a,q),times(kappa*r*r,a,a,a,a))
        for index,val in p.items():poly[index]=poly.get(index,0)+b*val
    for i in I:
        radial=sum(X[i][k]*grad[3*i+k,] for k in D)
        for k in D:
            index=3*i+k
            grad[index,]-=radial*X[i][k]
            poly[index,index]-=radial/2
    grad=plus(grad,times(price,f0,v))
    loss=r*sum(z*z for z in grad.values()).sqrt()
    assert loss<A('.000001')
    # W x is zero after Procrustes alignment.
    for k in D:
        j,l=(k+1)%3,(k+2)%3
        W=plus(*(plus(times(X[i][j],coord(i,l)),times(-X[i][l],coord(i,j))) for i in I))
        poly=plus(poly,times(2,W,W))
    eta=(E-A('185.28753615')-A('.000001'))/(r*r)
    assert eta>reserve
    poly=plus(poly,times(eta-reserve,S),times(-reserve,S,S))
    print("Center adjusted energy",E.str(14),"linear loss",loss.str(6))
    return poly


def encoded(poly):
    lines=[str(len(poly))]
    for p,z in poly.items():
        w=z*2**54
        k=int((w.mid()+A('.5')).floor().unique_fmpz())
        assert abs(w-k)<1 and abs(k)<2**63 and 2<=len(p)<=4
        lines.append(' '.join(map(str,(len(p),k,*p))))
    return ('\n'.join(lines)+'\n').encode()


def check():
    count=envelope('.732','.34','.62','4.96','1.99')
    print("Verified scalar envelope on",count,"Bernstein boxes")
    X=center()
    poly=target(X)
    raw=lzma.decompress((ROOT/'factors.xz').read_bytes())
    off=(m*(m+1)//2+n*(n+1)//2)*4
    assert len(raw)==off+2*22*m*4
    # L0 phi=0 is the sphere relation X_i dot x_i + r |x_i|^2/2=0.
    L=struct.unpack_from('<'+str(22*m)+'i',raw,off)
    err=A(0)
    for i in I:
        T={}
        for j in D:
            k=3*i+j
            T[k]=X[i][j]
            T[n+k*(k+1)//2+k]=r/2
        for j in range(m):
            err+=(A(L[m*i+j])/2**29-T.get(j,0))**2
    with tempfile.TemporaryDirectory() as out:
        file=Path(out)/'squares'
        subprocess.run(['g++','-O3','-march=native','-std=c++20',str(ROOT/'squares.cpp'),'-o',file],check=True)
        data=subprocess.check_output([file],input=raw+encoded(poly))
    q,e2,e3,e4=map(int,data.split())
    sphere=4*err.sqrt()*A(q).sqrt()/2**25
    residual=sum(A(z).sqrt() for z in (e2,e3,e4))/2**54
    print("Sphere charge",sphere.str(5),"polynomial charge",residual.str(5))
    assert (reserve-sphere-residual)*r**2>A("185.287614")-A("185.28753615")
    print("PASS E > 185.287614 in the stated neighborhood")
    # Conversion to unordered Gram norm.
    assert A('7.3179')*r**2-r**4/2>A('.916')**2
    print("PASS Procrustes radius .34, unordered Gram radius .916")


if __name__=='__main__':
    check()
