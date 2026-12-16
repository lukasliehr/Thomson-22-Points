"""Rational bivariate Bernstein test for the quartic pair bounds."""
from fractions import Fraction as Q
from math import comb,lcm


if not __debug__:
    raise RuntimeError('Assertions required')


def add(*args):
    t = {}
    for p in args:
        for i,v in p.items():
            t[i] = t.get(i,0)+v
    return {i:v for i,v in t.items() if v}


def mul(*args):
    t = {(0,0):Q(1)}
    for p in args:
        if not isinstance(p,dict): p = {(0,0):Q(p)}
        t = add(*({(i+k,j+l):v*w for (k,l),w in p.items()} for (i,j),v in t.items()))
    return t


def bernstein(expr):
    """Substitute 2u-1 and 2v-1 and convert to tensor Bernstein coefficients."""
    m,n = 9,5
    def coeff(i,k,r):
        return sum(Q(comb(k,t)*2**t*(-1)**(k-t)*comb(i,t),comb(r,t)) for t in range(k+1))
    assert all(0<=i<=m and 0<=j<=n for i,j in expr)
    p = [[sum(z*coeff(i,k,m)*coeff(j,l,n) for (k,l),z in expr.items())
          for j in range(n+1)] for i in range(m+1)]
    s = lcm(*(x.denominator for row in p for x in row))
    return [[int(x*s) for x in row] for row in p]


def halves(M):
    """de Casteljau subdivision of rows at 1/2, retaining a common scale."""
    n = len(M[0])-1
    ls,rs = [],[]
    for p in M:
        left,right = [p[0]<<n],[p[-1]<<n]
        for j in range(n-1,-1,-1):
            p = [a+b for a,b in zip(p,p[1:])]
            left.append(p[0]<<j)
            right.append(p[-1]<<j)
        ls.append(left)
        rs.append(right[::-1])
    return ls,rs


def check(t,r,g,m,k):
    t,r,g,m,k = map(Q,(t,r,g,m,k))
    # |a|,|q| <= 1/256
    e = Q(1,256)
    w = Q(35,8)-Q(63,8)*2*e
    u = Q(3,2)-g-10*e-2*e*w
    v = w*(1-2*e)-k
    assert u>0 and w>0 and 4*u*v>(Q(15,2)-m)**2
    # Constraints valid up to the specified upper bound on the center product.
    B = r*r/(4*(1-t))
    K = (1+t)/(1-t)
    assert B<Q(1,4) and K-B>1 and 2*r*r<(2*(1-t))**2
    one,a,q = mul(1),{(1,0):1},{(0,1):1}
    z = add(a,q)
    z0 = add(one,mul(-2,z))
    p = add(one,z,mul('1.5',a,a),mul(3,a,q),mul('2.5',a,a,a),
            mul(g,q,q),mul(m,a,a,q),mul(k,a,a,a,a))
    cons = [add(one,mul(-1,z0,p,p)),
            add(mul(2,B),mul(-2,q),mul(-1,add(a,mul(B)),add(a,mul(B)))),
            add(mul(2*K,B),mul(2*K,q),mul(-1,add(a,mul(-B)),add(a,mul(-B))))]
    def prove(C,lo,hi,x,y,depth):
        if all(min(row)>=0 for row in C[0]): return 1
        if any(all(max(row)<0 for row in c) for c in C[1:]): return 1
        if max(map(abs,(lo,hi,x,y)))<=e: return 1
        assert depth<60,(lo,hi,x,y)
        L,R=zip(*(halves(c) for c in C))
        mid=(x+y)/2
        tr=lambda c:[list(zip(*z)) for z in c]
        return prove(tr(L),x,mid,lo,hi,depth+1)+prove(tr(R),mid,y,lo,hi,depth+1)
    return prove(list(map(bernstein,cons)),Q(-1),Q(1),Q(-1),Q(1),0)


if __name__=='__main__':
    import sys
    print(check(*sys.argv[1:]))
