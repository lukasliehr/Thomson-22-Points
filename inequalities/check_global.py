"""Exact O(3)-invariant second product moments, after the four-family checkpoint."""
from collections import Counter
from itertools import product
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
from verify4 import I,P,U1,B1,determinant,face,support
from check import add,constant,exponents,scale,sub,times

def characters():
    """Only real characters with values in {+1,-1} are needed."""
    m=len(c.group)
    assert 1<=m<=4
    for sigma in product((1,-1),repeat=m):
        chi=dict(zip(c.group,sigma))
        if all(chi[tuple(g[i] for i in h)]==chi[g]*chi[h] for g in c.group for h in c.group):
            yield chi

class Global(Conditional):
    def initialize(self):
        super().initialize()
        self.cross={}
        self.one={}
        for e,(m,r) in self.coords.items():
            self.one[e]=add({-1:m},scale(self.pair_moments[e][1],r))

    def pair(self,e):
        if not e or e[0]==e[1]:return {-1:1}
        return self.one[c.rep(tuple(sorted(e)))]

    def two(self,e,f):
        """E[(x_i dot x_j)(x_k dot x_l)] in ordinary coordinates."""
        if not e or e[0]==e[1]:return self.pair(f)
        if not f or f[0]==f[1]:return self.pair(e)
        x,y=min(tuple(sorted((c.move(e,g),c.move(f,g)))) for g in c.group)
        if (x,y) in self.cross:return self.cross[x,y]
        if x==y:
            m,r=self.coords[x]
            v=add({-1:m*m+r*r/2},scale(self.pair_moments[x][1],2*m*r),
                  scale(self.pair_moments[x][2],r*r/2))
        elif set(x)&set(y):
            t=tuple(sorted(set(x+y)))
            tr=c.rep(t)
            g=next(p for p in c.group if c.move(t,p)==tr)
            E,U,X=self.triples[tr]
            a,b=(E.index(c.move(d,g)) for d in (x,y))
            v=add(*(scale(X[k],w) for k,w in times(U[a],U[b]).items()))
        else:
            v=self.new()
        self.cross[x,y]=v
        return v

    def normalized(self,e,f):
        m,r=self.coords[c.rep(e)]
        n,s=self.coords[c.rep(f)]
        return scale(add(self.two(e,f),scale(self.pair(e),-n),scale(self.pair(f),-m),{-1:m*n}),
                     1/(r*s))

    def inner(self,k,e,f):
        if k==0:return self.two(e,f)
        i,j=e
        a,b=f
        u=self.two((i,a),(j,b))
        v=self.two((i,b),(j,a))
        if k==1:return sub(u,v)
        assert k==2
        return sub(scale(add(u,v),Q(1,2)),scale(self.two(e,f),Q(1,3)))

    def legendre(self):
        super().legendre()
        for chi in characters():
            for kind in (0,1,2):
                start={0:[()],1:[],2:[(i,i) for i in c.vertices]}[kind]
                rows=[]
                for e in start+c.orbits:
                    image=Counter()
                    for g,s in chi.items():
                        h=tuple(g[i] for i in e)
                        sign=-1 if kind==1 and h[0]>h[1] else 1
                        image[tuple(sorted(h))]+=s*sign
                    if any(image.values()):rows.append((e,image))
                def entry(i,j):
                    out={}
                    for y,s in rows[j][1].items():
                        if s:addto(out,self.inner(kind,rows[i][0],y),Q(s,len(c.group)))
                    return out
                self.block(len(rows),entry)

    def patch(self,H):
        """Use the same conditional tests on both types of central edge."""
        assert len(H)==len(set(H))==4 and all(type(i) is int and i in c.V for i in H)
        assert face(H,(0,1,2)) and face(H,(0,1,3))
        E=[c.edge(H[i],H[j]) for i,j in P]
        split=c.rep(E[0]) in self.weak
        G=[[U1]*4 for _ in I]
        for k,(i,j) in enumerate(P):
            m,r=self.coords[c.rep(E[k])]
            G[i][j]=G[j][i]=add(constant(m,6),scale(B1[k+1],r))
        D=determinant(G)
        pivot=max((e for e in D if len(support(e))==4 and sum(e)==4),key=lambda e:abs(D[e]))

        def restriction(e,S,weak):
            t=tuple(sorted(H[i] for i in S))
            tr=c.rep(t)
            p=next(g for g in c.group if c.move(t,g)==tr)
            edges,_,X=self.triples[tr]
            old=[c.move(u,p) for u in E]
            exp=tuple(e[old.index(u)] for u in edges)
            if weak:X=self.split[tr][1][edges.index(old[0])]
            return X[exp]

        full,partial={},{}
        for e in exponents(4,6):
            if e==pivot:continue
            S=support(e)
            if not S:
                V={-1:1}
            elif len(S)==2:
                k=P.index(S)
                V=self.pair_moments[c.rep(E[k])][e[k]]
            elif len(S)==3 and (face(H,S) or sum(e)<=2):
                V=restriction(e,S,False)
            elif len(S)==4 and sum(e)==2:
                x,y=[E[k] for k,n in enumerate(e) if n]
                assert not set(x)&set(y)
                V=self.normalized(x,y)
            elif len(S)==4 and sum(e)==3 and hasattr(self,'third'):
                V=self.third(e,E)
            else:
                V=self.new()
            full[e]=V
            if split:
                if 2 in S and 3 in S:partial[e]=self.new()
                else:partial[e]=restriction(e,(0,1,3 if 3 in S else 2),True)
        for X in (full,partial) if split else (full,):
            X[pivot]=add(*(scale(X[e],-q/D[pivot]) for e,q in D.items() if e!=pivot))
        if split:
            self.condition(G,E,True,partial)
            full={e:sub(v,partial[e]) for e,v in full.items()}
        self.condition(G,E,False,full)

def evaluate(path,model=Global,extra=()):
    w=decode(lzma.decompress(Path(path).read_bytes()))
    row=w['row']
    assert type(row) is int and row in {12279,262,264,455}
    c.check_graph(row)
    given=json.loads((ROOT/'continuation/restrictions.json').read_text())[str(row)]
    known=set(map(tuple,given["strong"]))|set(extra)
    assert known<=c.edges
    prior={c.rep(e) for e in known}
    assert all(c.move(e,g) in known for e in prior for g in c.group)
    c.allowed.difference_update(prior)
    c.Checker.root_data.cache_clear()
    f.lowdet()
    geometry()
    with tempfile.TemporaryDirectory() as d:
        raw=Path(d)/'data.xz'
        raw.write_bytes(lzma.compress(canonical(w),preset=0))
        obj=model(raw,row,False)
    obj.initialize()
    obj.counts_and_slopes()
    obj.legendre()
    obj.roots()
    obj.intervals()
    assert next(obj.factors,None) is None
    assert all(type(v) in (int,Q) for v in obj.residual.values())
    loss=sum(abs(v) for i,v in obj.residual.items() if i!=-1)
    bound=Q(obj.residual[-1]-loss)/obj.unit
    print('row',row,'bound_floor_16',bound*10**16//1,'loss_ceil_16',-(-loss*10**16//obj.unit),flush=True)
    return row,bound

if __name__=='__main__':
    f.cut()
    assert len(sys.argv)>1
    for path in sys.argv[1:]:evaluate(path)
