"""Interpolate the three coordinates of a corner in the orthonormal frame of an edge."""
from domain import *
import math,sys
def majorant(box,w):
    delta=min(1+2*x*y*z-x*x-y*y-z*z for x,y,z in product(*box))
    K=max(max(abs(x-y*z),abs(y-x*z),abs(z-x*y)) for x,y,z in product(*box))
    def inv(q,m):
        r=[Q(1+isqrt(int(10000/q)),100)]
        assert q*r[0]**2>1
        for n in range(1,7):
            r.append(((2*n-1)*m*r[n-1]+(n-1)*(r[n-2] if n>=2 else 0))/(n*q))
        return r
    r=inv(delta,K);v=inv(1-B*B,B)
    z=[Q(1)]+[(K*r[j-1]+(r[j-2] if j>1 else 0))/j for j in range(1,7)]
    L=Q(16,5)
    err=Q(7,100)*(w/2)**6*(1+L+L*L)
    g=sum(z[i]*v[6-i] for i in range(7))
    sp=2*Q(8,5)*Q(comb(12,6),4**6)/(1-B)**6
    assert max(g,sp)*err*U<800
def make():
    validate()
    majorant([(A,B)]*3,(B-A)/8)
    majorant([(W,A),(H,B),(H,B)],max((A-W)/6,(B-H)/12))
    ctx.prec=120
    E=fmpq_mat([[R(comb(N,p)*i**p*(N-i)**(N-p),N**N) for p in range(N+1)] for i in range(N+1)])
    D=E.inv()
    den=lcm(*(int(v.denominator) for v in D.entries()))
    C=np.array([[int(D[i,j]*den) for j in range(6)] for i in range(6)],dtype=object)
    norm=max(sum(abs(r)) for r in C)
    assert norm>den and norm**3*U<den**3*I
    def scaled(v):
        y=int((v*I).mid().floor().unique_fmpz())
        if not abs(v*I-y)<1:y+=1
        assert abs(v*I-y)<1
        return y
    def transform(M,d):
        for j in range(d):
            a=np.moveaxis(M,j,0)
            a[:]=(C@a.reshape(-1,6,int(a.size//a.shape[0]))).reshape(a.shape)
        v=np.asarray((M*U)//(den**d*I),np.int64)
        assert np.max(abs(v))<=2*U
        return v
    def axis(q,r,n):
        return [arb(R(p.numerator,p.denominator)) for i in range(6*n) for p in (q+(r-q)*(5*(i//6)+i%6)/(5*n),)]
    def corner(x,y,z):
        a,b,c=len(x),len(y),len(z)
        M=np.empty((a,b,c,3),dtype=object)
        for i,t in enumerate(x):
            p=1/(2+2*t).sqrt();q=1/(2-2*t).sqrt()
            for j,u in enumerate(y):
                for k,v in enumerate(z):
                    s=(u+v)*p;d=(v-u)*q
                    g=(1-s*s-d*d).sqrt()
                    M[i,j,k]=[scaled(s),scaled(d),scaled(g)]
        return transform(M,3)
    def blocks(X):
        a,b,c=X.shape[:3]
        return np.ascontiguousarray(X.reshape(a//6,6,b//6,6,c//6,6,9).transpose(0,2,4,1,3,5,6).reshape(-1,216,9))
    u,v,w=axis(A,B,8),axis(W,A,6),axis(H,B,12)
    full=corner(u,u,u)
    opp=corner(v,w,w)
    rim=corner(w,v,w)
    f=blocks(np.concatenate([full,full.transpose(2,0,1,3),full.transpose(1,2,0,3)],3))
    # For q=1, corner(w_1,w_2,v_0) is corner(w_1,v_0,w_2) with the second coordinate negated.
    r=blocks(np.concatenate([opp,rim.transpose(1,0,2,3)*np.array([1,-1,1]),rim.transpose(1,2,0,3)],3))
    from pathlib import Path
    ag,rg,ec,pi=tables()
    G=Path('../global')
    data=dict(angle=ag,edge=ec,pi=pi,outer=np.fromfile(G/'basis.bin',np.int64),ix=np.fromfile(G/'index.bin',np.int32),aux=np.fromfile(G/'poly.bin',np.int64),edgep=np.zeros((2001,156),np.int64))
    X=np.concatenate([data['angle'],np.concatenate([f,r])],2)
    assert X.shape==(1376,216,12)
    data['angle']=np.ascontiguousarray(X)
    data['ranges']=np.ascontiguousarray(np.stack((X.min(1),X.max(1)),axis=2))
    data['norms']=extra()
    np.savez('regions.npz',**data)
    print('enclosed face coordinates',X.shape)
def extra():
    from table import chord
    out=[]
    for lo,hi in domains()[:45]:
        a,b=Q(chord(hi),10**9),Q(chord(lo)+1,10**9)
        assert 0<a<=b and a*a<=2-2*hi and b*b>=2-2*lo
        den=parts(bernstein([Q(0),Q(1)],a,b,19),5)
        y=parts(bernstein([Q(0)]*3+[Q(1)],a,b,19),5)
        for t,q in enumerate(zip(den,y,strict=True)):
            x=a+(b-a)*Q(2*t+1,64)
            for d,r in zip(*q,strict=True):
                z=r/d
                for c2,p in [(4-x*x,4-z),(x*x,z)]:
                    c=Q(isqrt(int(c2*10**18)),10**9)
                    assert c>0
                    out.append(math.ceil(U*(c*c+p)/(2*c)))
    Y=np.array(out,dtype=np.int64)
    assert Y.size==45*640*2 and np.max(np.abs(Y))<4*U and np.min(Y)>=0
    return Y
if __name__=='__main__':make()
