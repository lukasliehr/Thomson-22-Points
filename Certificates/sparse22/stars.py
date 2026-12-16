"""Six local angle tests using products only on the common contact graph."""
from itertools import product, combinations
from two import H,graph,mesh,template
from inverse import A, dot, candidate, HERE, REF

if not __debug__:
    raise RuntimeError('Assertions required')

LINKS={8:(16,9,2,1,7),15:(7,14,20,21,16),
       4:(11,12,5,0,3),10:(3,9,17,18,11),
       7:(8,1,6,14,15),16:(15,21,17,9,8)}


def audit(P,v,L):
    down=v in (8,15,4,10)
    r=A('.0306' if down else ('.042' if v==7 else '.045'))
    S=template.orientation(graph(264))
    E={mesh.edge(v,j) for j in L}
    for i,j in zip(L,L[1:]):
        assert S[v,i]==j
        E.add(mesh.edge(i,j))
    assert len(E)==9 and E<=H
    pair=mesh.edge(L[0],L[-1])
    assert pair==((7,16) if v in (8,15) else ((3,11) if down else (8,15)))
    if not down:assert S[v,L[-1]]==L[0]
    theta=-2*A.pi()
    grad=[A(0) for _ in range(9)]
    for i in range(5):
        j=(i+1)%5
        u=dot(P[v],P[L[i]])
        z=dot(P[v],P[L[j]])
        w=dot(P[L[i]],P[L[j]]) if i<4 else A('.475')
        theta+=((w-u*z)/((1-u*u)*(1-z*z)).sqrt()).acos()
        # A full box guarantees regularity. If seeking a decrease, all
        # spokes can then be clipped from above at their nominal values
        # and all four links clipped from below.
        b=r if i<4 else A(0)
        U=(u-r,u+r)
        Z=(z-r,z+r)
        W=(w-b,w+b)
        def det(x,y,t):
            return 1+2*x*y*t-x*x-y*y-t*t
        assert all(det(*q)>0 for q in product(U,Z,W))
        if down:
            assert Z[0]>U[1]*W[1] and U[0]>Z[1]*W[1]
            U=(u-r,u)
            Z=(z-r,z)
            W=(w,w+b)
        def maximum(vals):
            ans=A(0)
            for value in vals:ans=ans.max(value)
            return ans
        D=maximum(1/det(*q).sqrt() for q in product(U,Z,W))
        grad[i]+=D*maximum(abs(y-x*t) for x,y,t in product(U,Z,W))/(1-U[1]**2)
        grad[j]+=D*maximum(abs(x-y*t) for x,y,t in product(U,Z,W))/(1-Z[1]**2)
        if i<4:grad[5+i]=D
    margin=theta if down else -theta
    assert margin>r*sum(g*g for g in grad).sqrt()
    return E


def verify():
    X=candidate()
    p,=[list(map(int,s.split('\t')[2].split())) for s in
        (HERE/'labels/shared.tsv').read_text().splitlines()[1:] if int(s.split()[0])==REF]
    P=[X[p.index(i)] for i in range(22)]
    stars={v:audit(P,v,L) for v,L in LINKS.items()}
    for L in ((8,15,4,10),(4,7,16)):
        assert all(not stars[i]&stars[j] for i,j in combinations(L,2))
    assert 2*A('.0306')**2>A('.04327')**2
    assert A('.0306')**2+A('.042')**2+A('.045')**2>A('.0687')**2
    print('PASS 58-contact norm exceeds .04327 (B), .0612 (both) or .0687 (A).')


if __name__=='__main__':
    verify()
