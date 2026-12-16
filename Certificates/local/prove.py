"""Interval proof at N=22. Only python-flint and standard Python are used."""
from pathlib import Path
from itertools import combinations
import json,sys
from model import code,coords,slots,actions
from local import A, M, eye, pd, normed, derivatives, ctx
from graph import automorphisms
if not __debug__: raise RuntimeError("Enable assertions")
HERE=Path(__file__).resolve().parent
ctx.prec=452
n,m=22,66
pairs=list(combinations(range(n),2))
dec='19970166517668889656583961676107747066314733193793134955752198586582869743740721547002023751808879762531'
def dot(x,y):return sum(u*v for u,v in zip(x,y))
def energy(s):
    x=[[A(1 if t>0 else -1)*(s if abs(t)==4 else A(int(t!=0))) for t in a] for a in code]
    w=[[A(1 if t>0 else -1)*int(abs(t)==4) for t in a] for a in code]
    l=[dot(a,a) for a in x]
    g=[dot(a,b)/v for a,b,v in zip(x,w,l)]
    h=[dot(b,b)/v-2*c*c for b,v,c in zip(w,l,g)]
    E,D,H=A(0),A(0),A(0)
    for i,j in pairs:
        u=(l[i]*l[j]).sqrt()
        t=dot(x[i],x[j])/u
        t1=(dot(x[i],w[j])+dot(w[i],x[j]))/u-(g[i]+g[j])*t
        t2=2*dot(w[i],w[j])/u-2*(g[i]+g[j])*t1-((g[i]+g[j])**2+h[i]+h[j])*t
        f=1/(2-2*t).sqrt()
        E+=f; D+=f**3*t1; H+=f**3*t2+3*f**5*t1*t1
    return E,D,H
def root():
    d=10**len(dec)
    low=A(int(dec))/d;high=A(int(dec)+1)/d
    assert energy(low)[1]<0<energy(high)[1]
    assert energy(A('.1997', '.0001'))[2]>0
    s=low.union(high)
    E=energy(s)[0]; floor=(E*10**100).floor().unique_fmpz()
    assert floor is not None and E>A(floor)/10**100 and E<A(floor+1)/10**100
    assert E<A(18528753615)/10**8
    print('s strictly in (0.'+dec+', 0.'+str(int(dec)+1)+')')
    print('E floor to 100 places',str(floor)[:3]+'.'+str(floor)[3:])
    X=coords(s,A(1))
    G=M(X)*M(X).transpose()
    P=M(normed([[A(int(t)) for t in line.split()] for line in (HERE/'reference.txt').read_text().splitlines()]))
    L=P*P.transpose()
    meta=json.loads((HERE/'graph.json').read_text())
    graph=meta['adjacency']
    assert len(set(code))==22 and len(X)==22 and sum(map(sum,graph))==120
    for i,j in pairs:
        assert abs(G[i,j]-L[i,j])<A('1e-100')
        if graph[i][j]:assert A('.57735')<G[i,j]<A('.72775')
        else:assert G[i,j]<A('.29443')
    assert set(automorphisms(graph))=={tuple(p[3*i][0]//3 for i in range(22)) for p in actions()}
    assert len(list(actions()))==24 and len(list(automorphisms(graph)))==24
    print('PASS 60 exposed edges, order 24, reference Gram errors < 1e-100')
    return X
def tensors():
    rows=(HERE/'tensor.txt').read_text().splitlines()
    assert len(rows)==2
    for rank,row in zip((2,3),rows):
        count,inds=slots(rank)
        vals=[A(int(z))/10**6 for z in row.split()]; assert len(vals)==count
        out=[M(m,m) for i in range(1 if rank==2 else m)]
        for key,z in inds.items():
            B=out[0 if rank==2 else key[0]];a,b=key[-2:]
            B[a,b]=B[b,a]=vals[abs(z)-1]*(1 if z>0 else -1) if z else A(0)
        yield out[0] if rank==2 else out
def wide(X):
    ctx.prec=240
    T,F=tensors()
    r,k,delta,rho=A('.135'),A(20),A('.365'),A(22)/3
    r2=r*r
    assert 3*delta**2/rho<rho and delta**2<r2*(rho-r2/2)
    assert 2*A(2).sqrt()*r<A('.54')
    tan,rot,rad,HH,C,b=derivatives(X,True)
    K=(eye(n)*k-HH)*(A(1)/4)
    for i,j in pairs:
        v=2-2*dot(X[i],X[j]);assert v>A('.54')
        K[i,j]=K[j,i]=K[i,j]+A(49)/(32*v*v*v.sqrt())
    pd(T)
    for i in range(n):
        S=T*1
        for j in range(m):S[j,j]-=K[i,j//3]
        pd(S)
    B=tan+rad*k+rot*10-r2*T
    pd(B-eye(m)*A('.05'))
    D=[C[i]-F[i] for i in range(m)]
    F=[M(m,m,[F[i][j,l]+(D[i][j,l]+D[j][l,i]+D[l][i,j])/3 for j in range(m) for l in range(m)]) for i in range(m)]
    inv=B.inv(); V=[inv*f for f in F]
    left=M(m,m*m,[a for v in V for a in v.entries()])
    right=M(m,m*m,[a for v in V for a in v.transpose().entries()])
    G=left*right.transpose()
    H=(eye(m)*(1/r2)+15*rad*(1/r2)+100*rot)*(1/(1+15*r2/4))
    pd(H*A('.99')**2-G)
    print('PASS Gram radius .365, aligned radius .135, growth >= .0005 times displacement squared')
def compact(X):
    """The small-radius proof has no tensor file."""
    ctx.prec=240
    r,k,delta,rho=A('.029'),A(32),A('.0749'),A(22)/3
    mu=A('.015')
    assert 3*delta**2/rho<rho and delta**2<r*r*(rho-r*r/2)
    assert 2*A(2).sqrt()*r<A('.38')
    tan,rot,rad,HH,C,b=derivatives(X,True)
    pd(HH)
    B=tan+rad*k+rot*10-eye(m)*mu
    pd(B)
    inv=B.inv(); V=[inv*f for f in C]
    left=M(m,m*m,[a for v in V for a in v.entries()])
    right=M(m,m*m,[a for v in V for a in v.transpose().entries()])
    G=left*right.transpose()
    pd(eye(m)*34**2-G)
    assert 34*r<1 and mu-(k/4+49*b/32)*r*r>A('.000001')
    print('PASS Gram radius .0749, growth >= 1e-6 times displacement squared')
if __name__=='__main__':
    X=root()
    compact(X)
    if '--wide' in sys.argv: wide(X)
