"""Exact verifier for labelled restrictions after the four-family checkpoint."""
from pathlib import Path
import json
import lzma
import sys
import tempfile

if not __debug__:
    raise RuntimeError("Enable assertions")

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
sys.path.insert(0,str(ROOT/'third'))
from geometry.verify import Conditional,geometry,c,f,Q,addto
from transport import canonical,decode

def read(path):
    return decode(lzma.decompress(Path(path).read_bytes()))

def edge_set(items):
    assert isinstance(items,list)
    assert all(type(e) is list and len(e)==2 and all(type(i) is int for i in e) for e in items)
    k=set(map(tuple,items))
    assert len(k)==len(items) and k<=c.edges
    return k


def remove_empty_states(obj,weak,strong):
    """For a fully prescribed marking, discard moments of null events."""
    assert not weak&strong and weak|strong==c.edges
    assert obj.opts['level']==2
    assert set(obj.edgepieces)==set(c.edges)&set(c.orbits)
    zeros=set()
    for e,parts in obj.edgepieces.items():
        # A weak edge has no weak side. A strong edge has zero, one,
        # or two incident triangles containing another weak edge.
        n=0
        for k in c.C[e]:
            marked=sum(c.edge(i,k) in weak for i in e)
            assert marked+(e in weak)<=1
            n+=marked
        live=(c.low,c.a) if e in weak else ((c.a,c.rim,Q(626,1000))[n],c.b)
        assert sum(box==live for box,X in parts)==1
        for box,X in parts:
            if box==live:
                continue
            for term in X:
                nz=[j for j,t in term.items() if t]
                if len(nz)==1:
                    j,=nz
                    assert j!=-1
                    zeros.add(j)
    for j in zeros:
        obj.residual.pop(j,None)
    print('Zero moments of absent edge states',len(zeros))

def lower(path):
    w=read(path);row=w['row']
    assert type(row) is int and row in {12279,262,264,455}
    c.check_graph(row)
    given=json.loads((ROOT/'continuation/restrictions.json').read_text())[str(row)]
    known=edge_set(given['strong'])
    mode=w['fixed']
    weak,ban,mask,prior=map(lambda s:edge_set(mode[s]), ('weak','ban','mask','prior'))
    k,p,q=(mode[name] for name in ('min','price','maskprice'))
    assert all(type(t) is int and t>=0 for t in (k,p,q))
    assert 0<=k<=len(mask)
    assert weak or k
    full_group=list(c.group)
    keep=[g for g in full_group if all({c.move(e,g) for e in S}==S for S in (weak,ban,mask))]
    original=c.mesh.setup
    try:
        # check_graph verifies closure, nonemptiness and all adjacencies again.
        c.mesh.setup=lambda i:(c.A,keep)
        c.check_graph(row)
    finally:
        c.mesh.setup=original
    c.Checker.root_data.cache_clear()
    f.lowdet()
    geometry()
    implied=known|ban
    for i,j in weak:
        for t in c.C[i,j]:implied.update((c.edge(i,t),c.edge(j,t)))
        for a,b in [(i,j),(j,i)]:
            if sum(c.A[a])==5:
                implied.update(c.edge(a,t) for t in c.V if t!=b and c.A[a][t])
    assert prior<=c.allowed and all(c.move(e,g) in implied for e in prior for g in keep)
    c.allowed.difference_update(prior)
    assert all(c.rep(e) in c.allowed for e in weak|mask)
    with tempfile.TemporaryDirectory() as d:
        raw=Path(d)/'data.xz'
        raw.write_bytes(lzma.compress(canonical(w),preset=0))
        obj=Conditional(raw,row,False)
    obj.initialize()
    obj.counts_and_slopes()
    obj.legendre()
    obj.roots()
    obj.intervals()
    assert next(obj.factors,None) is None
    obj.residual[-1]+=p*len(weak)+q*k
    for S,price in [(weak,p),(mask,q)]:
        for e in S:addto(obj.residual,obj.weak[c.rep(e)][0],-price)
    if mode.get('exact_states',False):
        remove_empty_states(obj,weak,implied)
    assert all(type(v) in (int,Q) for v in obj.residual.values())
    loss=sum(abs(v) for i,v in obj.residual.items() if i!=-1)
    bound=Q(obj.residual[-1]-loss)/obj.unit
    print('row',row,'subgroup',len(keep),'bound_floor_16',bound*10**16//1,
          'weak',sorted(weak),'ban',sorted(ban),'count',k,'in',sorted(mask),flush=True)
    return row,bound,weak,ban,mask,k,full_group


def evaluate(path):
    result=lower(path)
    assert result[1]>c.upper
    return result

if __name__=='__main__':
    f.cut()
    assert len(sys.argv)>1
    for p in sys.argv[1:]:evaluate(p)
