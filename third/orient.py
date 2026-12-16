"""Numerical support for a common handedness on all the four-vector moment tests."""
from hinge import *
from scipy.linalg import qr
from itertools import product
from functools import lru_cache

@lru_cache(None)
def cut(E):
    V=4;z=exps(2,6)
    key={(i,e):j for j,(i,e) in enumerate(product(range(4),z))}
    mat=[]
    for i in range(4):
        for p in [const(k=6)]+[axis(r,k=6) for r in range(6)]:
            row=np.zeros(len(key))
            for j in range(4):
                t=const(k=6) if i==j else normed(E[E6.index(edge(i,j))],0,E6.index(edge(i,j)),6)
                for e,v in mm(p,t).items():row[key[j,e]]=v
            mat.append(row)
    mat=np.array(mat)
    Q0,R,ix=qr(mat,pivoting=True,mode='economic')
    n=len(mat)
    assert np.abs(np.diag(R)).min()>1.e-7
    V=np.linalg.solve(mat[:,ix[:n]],-mat[:,ix[n:]])
    return key,ix,V
def orientation(B,U,value,link,H,E):
    key,ix,Mat=cut(E)
    n=len(Mat)
    ids=[B.new() for _ in range(Mat.shape[1])]
    V=[None]*len(ix)
    for i in range(n):V[ix[i]]={j:c for j,c in zip(ids,Mat[i]) if abs(c)>1.e-13}
    for i,j in enumerate(ids):V[ix[i+n]]=unit(j)
    def orient(i,p):
        d={}
        for e,q in p.items():addto(d,V[key[i,e]],q)
        return d
    B.qrdata.append(ix[:n].tolist())
    basis=[const(k=6)]+[axis(i,k=6) for i in range(6)]
    basis2=[unit(e) for e in exps(2,6)]
    S=len(basis2)
    B.block(S+4,('quad',H,'orient'),('hinge',H))
    for i,p in enumerate(basis2):
        for j,q in enumerate(basis2[:i+1]):B.row(i,j,value(mm(p,q)))
    for i in range(4):
        for j,p in enumerate(basis2):B.row(S+i,j,orient(i,p))
        for j in range(i+1):
            d=minor(U,(i,),(j,))
            B.row(S+i,S+j,value(d))
            if i==j and i in (2,3) and isface(H,[a for a in range(4) if a!=i]):
                pass
    for i in (2,3):
        if not (isface(H,[0,1,2]) and isface(H,[0,1,3])):continue
        L=.216;R=.775
        for sign,t in [(1,L),(-1,R)]:
            B.block(7,('quad',H,'volume',i,sign),('hinge',H))
            for a,p in enumerate(basis):
                for b,q in enumerate(basis[:a+1]):
                    r=mm(p,q)
                    B.row(a,b,scale(sub(orient(i,r),scale(value(r),t)),sign))
        B.block(1,('quad',H,'slack',i),('hinge',H))
        B.row(0,0,many(scale(orient(i,basis[0]),R+L),scale(value(minor(U,(i,),(i,))),-1),unit(c=-R*L)))
    W=[((i,),p) for i in range(4) for p in basis]+[(e,p) for e in E6 for p in basis]
    B.block(len(W),('quad',H,'joint'),('hinge',H))
    for a,(e,p) in enumerate(W):
        for b,(f,q) in enumerate(W[:a+1]):
            pq=mm(p,q)
            if len(e)==1:B.row(a,b,value(mm(U[e[0]][f[0]],pq)))
            elif len(f)==2:
                u=sub(mm(U[e[0]][f[0]],U[e[1]][f[1]]),mm(U[e[0]][f[1]],U[e[1]][f[0]]))
                B.row(a,b,value(mm(u,pq)))
            elif f[0] not in e:
                j=6-e[0]-e[1]-f[0]
                B.row(a,b,scale(orient(j,pq),signature((e[0],e[1],f[0],j))))
