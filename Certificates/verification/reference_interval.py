"""Recompute the 22-point parameter and energy using only Python integers.

No floats or third-party modules enter the calculation. An interval (l,h)
stands for [l/UNIT,h/UNIT]. This audit verifies the stationary parameter,
the energy on that family, and the graph used to label the reference.
The global inequality is a separate calculation.
"""
from collections import Counter
from itertools import combinations, product
from math import isqrt, prod
from pathlib import Path
import ast
import json

if not __debug__:
    raise RuntimeError("Enable assertions")
ROOT = Path(__file__).resolve().parents[1]
UNIT = 10**146


def I(k):
    return k*UNIT, k*UNIT


def plus(*terms):
    return sum(x[0] for x in terms), sum(x[1] for x in terms)


def mul(*terms):
    a,b=I(1)
    for x,y in terms:
        vals=(a*x,a*y,b*x,b*y)
        a,b=min(vals)//UNIT,-((-max(vals))//UNIT)
    return a,b


def inv(interval):
    a,b=interval
    assert 0<a<=b
    return UNIT**2//b,-((-UNIT**2)//a)


def root(interval):
    a,b=interval
    assert 0<=a<=b
    return isqrt(a*UNIT),isqrt(b*UNIT)+1


def power(x,n):
    return mul(*([x]*n))


def configuration():
    # The same symbols as local/model.py. Validate the complete orbit as a set
    # before using that file to order the labels.
    expected={tuple(sign*int(j==i) for j in range(3)) for sign in (-1,1) for i in range(3)}
    for signs in product([-1,1],repeat=3):
        if prod(signs)==1:
            expected.add(tuple(2*v for v in signs))
        else:
            for i in range(3):
                expected.add(tuple(v*(4 if i==j else 3) for j,v in enumerate(signs)))
    module=ast.parse((ROOT/'local/model.py').read_text())
    value,=[s.value for s in module.body if isinstance(s,ast.Assign)
            and any(isinstance(v,ast.Name) and v.id=='code' for v in s.targets)]
    rows=ast.literal_eval(value)
    assert len(rows)==len(expected)==22 and set(rows)==expected
    return rows


def signature(x,y):
    # t(s)=(a+b*s+c*s^2) * (2+s^2)^(-p/2) * 3^(-q/2)
    g=[0,0,0]
    for u,v in zip(x,y):
        if u*v:
            g[int(abs(u)==4)+int(abs(v)==4)] += 1 if u*v>0 else -1
    kinds=[max(map(abs,z)) for z in (x,y)]
    return (*g,kinds.count(4),kinds.count(2))


rows=configuration()
pairs=list(combinations(range(22),2))
classes={(i,j):signature(rows[i],rows[j]) for i,j in pairs}
multiplicity=Counter(classes.values())
assert len(multiplicity)==17 and sum(multiplicity.values())==231


def evaluate(s):
    D=plus(I(2),mul(s,s))
    R=inv(D)
    u=inv(root(D))
    v=inv(root(I(3)))
    E,F1,F2=I(0),I(0),I(0)
    products={}
    for key,count in multiplicity.items():
        a,b,c,p,q=key
        g=plus(I(a),mul(I(b),s),mul(I(c),s,s))
        g1=plus(I(b),mul(I(2*c),s))
        factor=mul(power(u,p),power(v,q))
        t=mul(factor,g)
        products[key]=t
        t1=mul(factor,plus(g1,mul(I(-p),s,R,g)))
        t2=mul(factor,plus(I(2*c),mul(I(-2*p),s,R,g1),mul(I(-p),R,g),
                           mul(I(p*(p+2)),s,s,R,R,g)))
        z=inv(root(plus(I(2),mul(I(-2),t))))
        E=plus(E,mul(I(count),z))
        F1=plus(F1,mul(I(count),power(z,3),t1))
        F2=plus(F2,mul(I(count),power(z,3),t2),
                mul(I(3*count),power(z,5),t1,t1))
    return E,F1,F2,products


def prefix(x,n):
    step=UNIT//10**n
    lo,hi=x
    assert lo//step==hi//step and lo%step>0 and hi%step>0
    z=lo//step
    return f'{z//10**n}.{z%10**n:0{n}d}'


def verify():
    a,b=1996*(UNIT//10000),1998*(UNIT//10000)
    assert evaluate((a,b))[2][0]>0
    assert evaluate((a,a))[1][1]<0<evaluate((b,b))[1][0]
    while b-a>10**30:
        m=(a+b)//2
        l,h=evaluate((m,m))[1]
        if h<0:a=m
        elif l>0:b=m
        else:raise ArithmeticError("Insufficient precision to sign the derivative")
    s=prefix((a,b),104)
    energy,_,_,T=evaluate((a,b))
    E=prefix(energy,100)
    assert energy[1]*10**8 < 18528753615*UNIT
    assert all(x[1]<y[0] for x,y in zip(sorted(T.values()),sorted(T.values())[1:]))
    print('s lower endpoint',s)
    print('E lower endpoint',E)
    record=(ROOT/'local/local.log').read_text()
    assert f'({s},' in record and f'100 places {E}' in record
    assert s.replace('0.','',1) in (ROOT/'local/prove.py').read_text()

    adjacency=json.loads((ROOT/'local/graph.json').read_text())['adjacency']
    assert len(adjacency)==22 and all(len(row)==22 for row in adjacency)
    assert all(adjacency[i][i]==0 for i in range(22))
    for (i,j),k in classes.items():
        lo,hi=T[k]
        contact=lo*1000>475*UNIT
        assert adjacency[i][j]==adjacency[j][i]==contact
        if contact:
            assert lo*100000>57735*UNIT and hi*100000<72775*UNIT
        else:
            assert hi*100000<29443*UNIT
    degrees=list(map(sum,adjacency))
    assert Counter(degrees)=={5:12,6:10}
    for i,point in enumerate(rows):
        n=sum(adjacency[i][j] for j in range(22) if degrees[j]==6)
        assert (degrees[i],n)=={1:(6,2),2:(6,3),4:(5,3)}[max(map(abs,point))]
    print('PASS strict convexity, unique zero of derivative, 104 and 100 places.')
    print('PASS 17 distinct pair products, all adjacencies and three vertex types.')


if __name__=='__main__':
    verify()
