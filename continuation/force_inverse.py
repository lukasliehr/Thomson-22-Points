"""Finite checks for the 37-product theorem and an Arb reconstruction of the reference."""
from fractions import Fraction as Q
import json
from itertools import combinations as choose
from structure import HERE, V, REF, adj, faces, edge, mesh, template, four_cells
from inverse import A, dot, cross, candidate

if not __debug__:
    raise RuntimeError('Enable Python assertions')

# Template labels. Each station is near its own missing point, far from the other.
OMIT = (2,19)
STATIONS = (9,18)
START = (8,15)


def plan(records):
    a,b,c = map(Q,('.475','.795','.115'))
    # The far field is extended to the unit ball cut by w.x <= c.
    L2 = (1+Q(9,4)*(1+c)/(1-c))/(2-2*c)**3
    K2 = (2-2*a)**3
    assert L2*K2 < Q(895,1000)**2
    assert K2 < Q(1076,1000)**2
    assert 2*Q(895,1000)**1024 < Q(1,10**48)
    data = four_cells(sorted(records))
    competitors = [data[w] for w in ('0000','0100','1100','1-8')]
    assert sorted(i for i,_,_ in competitors)==sorted(records)
    common = set.intersection(*(E for i,p,E in competitors))
    F = faces(common)
    assert len(common)==57 and len(F)==34 and START in common
    assert START not in data['0110'][2] and data['0110'][0]==REF
    for i,p,E in competitors+[data['0110']]:
        N=adj(E)
        for w,x,y in ((9,2,19),(18,19,2),(20,19,2)):
            assert edge(w,x) in E
            if i!=REF:
                assert mesh.move(edge(w,x),p) in set(map(tuple,records[i]['strong']))
            assert edge(w,y) not in E and not N[w]&N[y]
    sides=[template.orientation(E) for i,p,E in competitors]
    live=set(START)
    steps=[]
    while len(live)<20:
        tri=next(set(f) for f in sorted(F) if set(f).isdisjoint(OMIT) and len(live&set(f))==2)
        v,=tri-live
        j,k=sorted(tri&live)
        if sides[0][j,k]!=v:
            j,k=k,j
        assert all(t[j,k]==v for t in sides)
        steps.append((v,j,k))
        live.add(v)
    inputs=[START]+[edge(v,j) for v,a,b in steps for j in (a,b)]
    assert len(steps)==18 and set(V)-live==set(OMIT) and len(set(inputs))==37
    assert set(inputs)<=common
    print('Competitors share 57 edges and 34 faces. Start with',START,'then',steps)
    print('PASS 37 distinct products, strong stations, far nonedges and contraction below .895')
    return steps,inputs,data['0110'][1]


def place(t,steps):
    assert len(t)==37 and 1-t[0]**2>0
    X=[None]*22
    X[8]=[A(1),A(0),A(0)]
    X[15]=[t[0],(1-t[0]**2).sqrt(),A(0)]
    for k,(v,i,j) in enumerate(steps):
        u,w=t[2*k+1:2*k+3]
        a,b=X[i],X[j]
        r=dot(a,b)
        d=1-r*r
        det=d-u*u-w*w+2*r*u*w
        assert d>0 and det>0
        X[v]=[((u-r*w)*p+(w-r*u)*q+det.sqrt()*h)/d for p,q,h in zip(a,b,cross(a,b))]
    return X


def projected(w,x,cap=False):
    t=dot(w,x)
    if cap and not t<A('.115'):
        assert t>A('.115')
        # Clipping changes the denominator but leaves the projection unchanged.
        t0=A('.115')
    else:
        t0=t
    r=(2-2*t0).sqrt()
    return [(u-t*v)/r**3 for u,v in zip(x,w)]


def inverse(w,z):
    a=A('.475')
    g2=dot(z,z)
    if g2<(1+a)/(8*(1-a)**2):
        t=a
    else:
        assert g2>(1+a)/(8*(1-a)**2)
        t=1-4/(1+(1+64*g2).sqrt())
    return [t*u+(2-2*t).sqrt()**3*v for u,v in zip(w,z)]


def pair(X):
    def mapper(i):
        w=X[i]
        terms=[projected(w,X[j]) for j in V if j!=i and j not in OMIT]
        residual=[-sum(a) for a in zip(*terms)]
        def step(y):
            return inverse(w,[a-b for a,b in zip(residual,projected(w,y,True))])
        return step
    f,g=map(mapper,STATIONS)
    x,y=X[9],X[18]
    # Midpoints are only trial inputs. Normalize into the closed ball,
    # then enclose the residual at the final trial using Arb.
    def trial(z):
        d=[v.mid() for v in z]
        return d if dot(d,d)<1 else [v/(dot(d,d).sqrt()+A('1e-80')) for v in d]
    for _ in range(120):
        x,y=trial(f(y)),trial(g(x))
    for z,b in [(x,f(y)),(y,g(x))]:
        assert dot(z,z)<=1
        assert sum((u-v)**2 for u,v in zip(z,b)) < A('1e-106')
    # Distance to the fixed point < 1e-53/(1-.895).
    return x,y


def test(records):
    steps,I,p=plan(records)
    # Change from fourth/labels/shared.tsv into the four-cell template.
    Y=candidate()
    old,=[list(map(int,line.split('\t')[2].split())) for line in
          (HERE.parent/'fourth/labels/shared.tsv').read_text().splitlines()[1:]
          if int(line.split('\t')[0])==REF]
    Y=[Y[old.index(p[i])] for i in V]
    if dot(Y[0],cross(Y[3],Y[4]))<0:
        Y=[[-v[0],v[1],v[2]] for v in Y]
    assert all(dot(Y[v],cross(Y[j],Y[k]))>0 for v,j,k in steps)
    measured=[dot(Y[i],Y[j]) for i,j in I]
    assert measured[0]<A('.29443') and A('.334978')-measured[0]>A('.04055')
    X=place(measured,steps)
    X[2],X[19]=pair(X)
    assert all(abs(dot(X[i],X[j])-dot(Y[i],Y[j]))<A('1e-50') for i,j in choose(V,2))
    print('PASS reference reconstruction from 37 inputs. All 231 product errors below 1e-50.')


if __name__=='__main__':
    test({int(i):s for i,s in json.loads((HERE/'restrictions.json').read_text()).items()})
