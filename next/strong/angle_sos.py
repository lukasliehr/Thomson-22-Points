"""Angle supports in a full labelled three-point comparison."""
from pathlib import Path
import json, itertools
from fractions import Fraction as R
from flint import arb,ctx
from theta_support import verify,scale,exponents
from vcore import U,P
def check(row,path,ck):
    ar=ck.check16; Q=ar.Q
    graph=ck.decode(row)
    data=ck.unpack(path)
    assert data.sizes==[1]*22 and data.edges==P and len(data.triples)==1540
    a,b=R('.475'),R('.795')
    contacts=set()
    for i,j in P:
        c=(graph[i]&graph[j]).bit_count()
        rec=data.pair[i,j]
        assert all(ar.as_fraction(t)==0 for t in rec['extra'])
        if graph[i]>>j&1:
            contacts.add((i,j))
            assert ar.as_fraction(rec['lo'])==a and ar.as_fraction(rec['hi'])==b
        else:
            lo=2*c*a*a/(1+(c-1)*b)-1
            hi=R('.115') if c==0 else R('.435') if c==1 else R('.47')
            assert ar.as_fraction(rec['lo'])<=lo<hi<=ar.as_fraction(rec['hi'])
    assert len(contacts)==60
    from profile import isos
    group=list(isos(graph,graph))
    orbits=[sorted({p[i] for p in group}) for i in range(22) if min(p[i] for p in group)==i]
    assert sorted(sum(orbits,[]))==list(range(22))
    faces=[t for t in data.triples if all(e in contacts for e in itertools.combinations(t,2))]
    assert len(faces)==40
    support=path.with_suffix('.json')
    polys=verify(json.loads(support.read_text()))
    ctx.prec=120
    den=10**15
    picenter=3141592653589793
    assert picenter<arb.pi()*den<picenter+1
    cache={}
    for tag,c in polys.items():
        for axis in range(3):
            A={}
            for e,v in zip(exponents(len(c)),c,strict=True):
                x={(0,0,0):Q(v,scale)}
                for j,k in enumerate(e):
                    x=ar.pmul(x,ar.axis_poly(ar.TAB.T(k),(j+axis)%3))
                ar.padd(A,x)
            cache[axis,int(tag)]=A
    delta={t:{} for t in faces}
    for tag in sorted(map(int,polys)):
        assert 100<=tag<200
        bit=tag%2
        sg=2*bit-1
        orb=orbits[((tag-100)//2)%len(orbits)]
        if tag not in data.zon:continue
        rec=data.zon.pop(tag)
        weight=Q(rec['Cm'][0][0],rec['den']*len(orb))
        assert weight>=0
        pi=Q(picenter+bit,den)
        for i in orb:
            star=[t for t in faces if i in t]
            deg=graph[i].bit_count()
            assert len(star)==deg
            for t in star:
                ar.padd(delta[t],cache[2-t.index(i),tag],weight)
                ar.padd(delta[t],{(0,0,0):-2*sg*pi*weight/deg})
    gain=Q(0)
    extra=path.with_suffix('.force')
    if extra.exists():
        from force_check import prepare
        off,change=prepare(ar,json.loads(extra.read_text()),graph,group,data)
        for t,poly in off.items():ar.padd(delta.setdefault(t,{}),poly)
        gain+=change
    for t,D in delta.items():
        p=ar.triple_poly(data,t)
        gain-=ar.lower_bound_box(p)[0]
        gain+=ar.lower_bound_box(ar.padd(p,D))[0]
    value=ar.as_fraction(ar.verify(data)['bound']+gain)
    print('Angle-SOS bound',ar.dec_floor(value,18),path.name)
    assert value>U
