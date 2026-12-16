"""Exact four-point supplement. No floating point arithmetic is used."""
import sys,json,lzma
from pathlib import Path
from itertools import combinations as choose, permutations
from functools import reduce,lru_cache
from gmpy2 import mpq as Q
if not __debug__:raise RuntimeError('Assertions required')
HERE=Path(__file__).parent.resolve()
ROOT=HERE.parent
sys.path.insert(0,str(ROOT/'next/hybrid'))
sys.path.insert(0,str(HERE/'cones'))
import check as c
from cut import verify as cut
from check import add,addto,scale,sub,constant,axis,times,square,exponents
I=range(4)
P=list(choose(I,2))
U1=constant(n=6)
B1=[U1]+[axis(i,n=6) for i in range(6)]
B2=[{e:1} for e in exponents(2,6)]
def alternate(a):
    return (-1)**sum(x>y for i,x in enumerate(a) for y in a[i+1:])
def determinant(G,omitrow=-1,omitcol=-1):
    rr=[i for i in I if i!=omitrow];cc=[i for i in I if i!=omitcol]
    return add(*(scale(reduce(times,(G[i][j] for i,j in zip(rr,p))),alternate(p)) for p in permutations(cc)))
@lru_cache(None)
def support(e):
    return tuple(i for i in I if any(e[k] and i in f for k,f in enumerate(P)))
def face(H,S):
    return all(c.A[H[i]][H[j]] for i,j in choose(S,2))
def lowdet():
    from itertools import product
    for intervals in [[(c.a,c.b)]*3,[(c.low,c.a),(c.rim,c.b),(c.rim,c.b)]]:
        for t,u,v in product(*intervals):
            assert 1-t*t-u*u-v*v+2*t*u*v>Q(47,1000)

class Four(c.Checker):
    def __init__(self,path,i,solid):
        super().__init__(path,i)
        with lzma.open(path,'rt') as f:w=json.load(f)
        self.solid=solid
        assert w.get('strong',False) is self.solid
        self.opts=w.get('four',{'local':True,'patches':[],'join':2,'compounds':''})
        self.gates=w.get('gates',0)
        self.rims=w.get('rims',0)
        self.done=set()
        assert self.gates in (0,1) and self.rims in (0,1)
        assert not self.rims or self.opts.get('local')
        assert self.angles is None
        assert type(self.opts['join']) is int and 0<=self.opts['join']<=4
        assert set(self.opts['compounds'])<=set('12')
        assert w['bits']>=10
    def counts_and_slopes(self):
        if self.solid:
            assert not self.weak and not c.allowed and not self.gates and not self.rims
            return
        super().counts_and_slopes()
    def initialize(self):
        super().initialize()
        self.edgepieces={}
        level=self.opts.get('level',0)
        if level==0:return
        assert level in (1,2)
        from shells import resolution
        E={e for e in c.orbits if e in c.edges}
        boxes={e:self.interval(e) for e in E}
        patches=((t,self.triples[t][0],parts) for t,(_,parts) in self.split.items())
        self.edgepieces,U=resolution(E,Q,c.rep,c.group,c.move,self.weak,patches,self.pair_moments,boxes,self.new,level)
        self.pair_moments.update(U)
        for t,(edges,polys,link) in self.triples.items():
            for i,e in enumerate(edges):
                if e in c.edges:
                    for j in range(5,self.D+1):
                        link[tuple(j if q==i else 0 for q in range(3))]=U[c.rep(e)][j]
        self.residual.clear()
        for e in c.orbits:
            for a,v in zip(c.minorant(*self.interval(e)),self.pair_moments[e],strict=True):
                addto(self.residual,v,a*c.multiplicity[e]*self.unit)
    def legendre(self):
        if self.opts.get('local'):
            import price
            price.validate()
            def faces():
                for t,(strong,parts) in self.split.items():
                    E=self.triples[t][0]
                    yield t,E,tuple(self.interval(c.rep(e)) for e in E),[(None,strong),*parts.items()]
            for q in price.apply(Q,times,c.vertices,c.allowed,c.rep,c.group,c.move,faces()):self.scalar(q)
            if self.rims:
                import rim
                for a in rim.matrices(Q,times,c.allowed,c.rep,c.group,c.move,faces()):
                    self.block(len(a),lambda i,j:a[i][j])
        super().legendre()
    def gram(self,link,p,d,n=3):
        if n==1 and d==9 and self.edgepieces:
            e=next(e for e,r in self.pair_moments.items() if r is link)
            if e in self.edgepieces:
                if e not in self.done:
                    self.done.add(e)
                    for _,M in self.edgepieces[e]:
                        for sign in (-1,1):
                            v=add(constant(n=1),scale(axis(0,n=1),sign))
                            super().gram(M,v,9,1)
                return
        if self.gates and n==1 and d==9:
            e=next(e for e,r in self.pair_moments.items() if r is link)
            if e not in c.edges and e not in self.done:
                self.done.add(e)
                from gate import blocks
                mass={k:v[0] for k,v in self.weak.items()}
                for q in blocks(e,c.A,c.C,c.rep,mass,link,self.new,self.interval(e),Q):
                    self.block(len(q),lambda i,j:q[i][j])
        super().gram(link,p,d,n)
    def intervals(self):
        super().intervals()
        for H in self.opts['patches']:self.patch(tuple(H))
    def patch(self,H):
        assert len(H)==len(set(H))==4 and all(type(i) is int and 0<=i<22 for i in H)
        G=[[U1]*4 for _ in I]
        edge=[c.edge(H[i],H[j]) for i,j in P]
        for k,(i,j) in enumerate(P):
            m,r=self.coords[c.rep(edge[k])]
            G[i][j]=G[j][i]=add(constant(m,6),scale(axis(k,n=6),r))
        det=determinant(G)
        # Match the monomial used in the proposal. The identity is valid
        # for any one of these monomials with nonzero coefficient.
        link={}
        for e in exponents(4,6):
            S=support(e)
            if not S:v={-1:1}
            elif len(S)==2:
                k=P.index(S)
                v=self.pair_moments[c.rep(edge[k])][e[k]]
            elif len(S)==3 and (face(H,S) or sum(e)<=self.opts['join']):
                t=tuple(sorted(H[i] for i in S))
                r=c.rep(t)
                g=next(p for p in c.group if c.move(t,p)==r)
                E,U,X=self.triples[r]
                z=tuple(e[next(k for k in range(6) if c.move(edge[k],g)==a)] for a in E)
                v=X[z]
            else:v=self.new()
            link[e]=v
        def take(poly):
            r={}
            for e,v in poly.items():addto(r,link[e],v)
            return r
        def gram(b,p):
            self.block(len(b),lambda i,j:take(times(times(b[i],b[j]),p)))
        gram(B2,U1)
        if self.opts['endpoints']:
            for e in B1[1:]:gram([U1]+B1[:0:-1],sub(U1,square(e)))
        if self.opts['sign'] and face(H,(0,1,2)) and face(H,(0,1,3)):
            # Opposite corners lie on opposite sides of the great circle.
            self.scalar(take(sub(scale(determinant(G,2,3),-1),constant(Q(47,1000),6))))
        for k in self.opts['compounds']:
            if k=='1':K=G
            if k=='2':
                K=[[sub(times(G[i][a],G[j][b]),times(G[i][b],G[j][a])) for a,b in P] for i,j in P]
            def entry(i,j):
                a,r=divmod(i,7);b,s=divmod(j,7)
                return take(times(K[a][b],times(B1[r],B1[s])))
            self.block(7*len(K),entry)
        for typ in self.opts.get('rich',''):
            if typ=='A':
                for e in B1[1:]:
                    for sign in (-1,1):
                        v=add(U1,scale(e,sign))
                        def weighted(i,j):
                            a,r=divmod(i,7);b,s=divmod(j,7)
                            return take(times(times(v,G[a][b]),times(B1[r],B1[s])))
                        self.block(28,weighted)
            elif typ=='T':
                E=P+[(i,i) for i in I]
                def tensor(i,j):
                    a,r=divmod(i,7);b,s=divmod(j,7)
                    u,v=E[a];x,y=E[b]
                    m=add(scale(times(G[u][x],G[v][y]),Q(1,2)),scale(times(G[u][y],G[v][x]),Q(1,2)),scale(times(G[u][v],G[x][y]),Q(-1,3)))
                    return take(times(m,times(B1[r],B1[s])))
                self.block(70,tensor)
            else:raise ValueError('unknown lift')
        # Remove a multiple of det(G), which vanishes pointwise in R^3.
        # This leaves all other new moments bounded by one.
        if self.opts['rank']:
            p=max([e for e in det if len(support(e))==4],key=lambda e:(abs(det[e]),e))
            loc,=link[p]
            assert link[p][loc]==1 and det[p]!=0
            mul=-Q(self.residual[loc])/det[p]
            addto(self.residual,take(det),mul)
            assert self.residual[loc]==0

def verify(path,i,solid=False):
    c.check_graph(i)
    if solid:c.allowed=set()
    c.Checker.root_data.cache_clear()
    lowdet()
    obj=Four(path,i,solid)
    return obj.check()
if __name__=='__main__':
    cut()
    for arg in sys.argv[1:]:
        if arg=='--strong':continue
        p=Path(arg);verify(p,int(p.stem),'--strong' in sys.argv)
