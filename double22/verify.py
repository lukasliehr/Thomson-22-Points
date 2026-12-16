"""Independent integer/rational verification of the two-insertion case."""
import lzma,sys,tempfile
from pathlib import Path
if not __debug__: raise RuntimeError("Enable assertions")
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
sys.path[:0]=[str(ROOT),str(ROOT/'third')]
from geometry.verify import Conditional,geometry,f,c,Q
from verify4 import I,P,B1,U1,determinant,face,support
from check import add,addto,scale,sub,axis,constant,exponents,times
from transport import decode,canonical
import price
W={(3,11),(8,15)}

def base_intervals():
    contacts=c.edges-W
    rims={c.edge(i,k) for e in W for i in e for k in c.C[e]}
    assert len(contacts)==58 and len(rims)==8 and rims<=contacts
    out={e:(c.low,c.a) if e in W else (c.rim if e in rims else c.a,c.b)
         for e in c.edges}
    assert contacts=={tuple(map(int,row.split())) for row in
                      (ROOT/'sparse22/common58.txt').read_text().splitlines()}
    for e in c.pairs:
        if e in c.edges:continue
        n=sum(all(c.edge(i,k) in contacts for i in e) for k in c.C[e])
        high=(Q(115,1000),Q(435,1000),c.a)[n]
        paths=sorted((sum(out[c.edge(i,k)][0] for i in e) for k in c.C[e]),reverse=True)
        low=Q(-1)
        for k in range(1,len(paths)+1):
            low=max(low,sum(paths[:k])**2/(2*k*(1+(k-1)*c.b))-1)
        out[e]=low,high
    assert all(-1<=lo<hi<1 for lo,hi in out.values())
    return out

class Double(Conditional):
    def interval(self,e):return self.ranges[e]
    def fresh_pair(self,e):
        lo,hi=self.interval(e)
        self.coords[e]=((hi+lo)/2,(hi-lo)/2)
        F=self.pair_moments[e]=[{-1:1}]+[self.new() for k in range(17)]
        coeff=c.minorant(lo,hi)
        for x,v in zip(F,coeff[:18],strict=True):addto(self.residual,x,v*self.unit)
        self.residual[-1]-=sum(map(abs,coeff[18:]))*self.unit
    def fixed_angles(self):
        def faces():
            for t,(E,U,X) in self.triples.items():
                if not set(E)<=c.edges:continue
                weak=[j for j,e in enumerate(E) if e in W]
                assert len(weak)<=1
                yield t,E,tuple(self.interval(e) for e in E),[(weak[0] if weak else None,X)]
        for row in price.apply(Q,times,c.vertices,sorted(W),c.rep,c.group,c.move,faces()):
            self.scalar(row)
    def inserted(self,H):
        E=[c.edge(H[i],H[j]) for i,j in P]
        assert E[0] in W and all(self.interval(e)==(c.rim,c.b) for e in E[1:5])
        G=[[U1]*4 for _ in I]
        for k,(i,j) in enumerate(P):
            m,r=self.coords[E[k]]
            G[i][j]=G[j][i]=add(constant(m,6),scale(B1[k+1],r))
        det=determinant(G)
        pivot=max((p for p in det if len(support(p))==4 and sum(p)==4),key=lambda p:(abs(det[p]),p))
        X={}
        for p in exponents(4,6):
            if p==pivot:continue
            L=support(p)
            if not L:q={-1:1}
            elif len(L)==2:
                k=P.index(L)
                q=self.pair_moments[E[k]][p[k]]
            elif len(L)==3 and (face(H,L) or sum(p)<=2):
                t=tuple(sorted(H[i] for i in L))
                edges,_,link=self.triples[t]
                q=link[tuple(p[E.index(e)] for e in edges)]
            else:q=self.new()
            X[p]=q
        X[pivot]=add(*(scale(X[e],-v/det[pivot]) for e,v in det.items() if e!=pivot))
        self.condition(G,E,True,X)
    def local_tests(self):
        for e in c.pairs:
            for sign in (-1,1):
                self.gram(self.pair_moments[e],add(constant(n=1),scale(axis(0,n=1),sign)),8,1)
        for t,(E,U,link) in self.triples.items():
            n=sum(e in c.edges for e in E)
            if n<2:continue
            self.gram(link,constant(),self.d)
            self.gram(link,c.determinant(U),self.d-2)
            for i in range(3):
                self.gram(link,add(constant(),axis(i)),self.d-1)
                self.gram(link,sub(constant(),axis(i)),self.d-1)
            if n==3:
                self.gram(link,c.determinant([scale(sub(u,constant(c.h*c.h)),1/(1-c.h*c.h)) for u in U]),self.d-2)
        for e in sorted(c.edges):
            H=(*e,*c.C[e])
            assert face(H,(0,1,2)) and face(H,(0,1,3))
            if e in W:self.inserted(H)
            else:f.Four.patch(self,H)
    def product(self,i,j):
        if i==j:return {-1:1}
        e=c.edge(i,j)
        m,r=self.coords[e]
        return add({-1:m},scale(self.pair_moments[e][1],r))
    def projections(self):
        for v in c.V:
            def entry(i,j):
                if i==v:return self.product(v,j)
                if j==v:return self.product(v,i)
                if i==j:
                    e=c.edge(v,i);m,r=self.coords[e]
                    return add({-1:m*m+r*r/2},scale(self.pair_moments[e][1],2*m*r),
                               scale(self.pair_moments[e][2],r*r/2))
                E,U,X=self.triples[tuple(sorted((v,i,j)))]
                if sum(e in c.edges for e in E)<2:return self.new()
                p,q=[U[E.index(c.edge(v,k))] for k in (i,j)]
                return add(*(scale(X[m],z) for m,z in times(p,q).items()))
            B={(i,j):entry(i,j) for i in c.V for j in range(i+1)}
            self.block(22,lambda i,j:B[i,j])
            rest=[i for i in c.V if i!=v]
            self.block(21,lambda i,j:sub(self.product(rest[i],rest[j]),B[rest[i],rest[j]]))

def start():
    rows=(ROOT/'sparse22/open.tsv').read_text().splitlines()
    assert rows[1:]==['264\t1\t0\t8-15','264\t2\t0\t3-11,8-15']
    c.check_graph(264)
    original=c.mesh.setup
    try:
        # The prescribed representative needs no permutation averaging.
        c.mesh.setup=lambda i:(c.A,[tuple(c.V)])
        c.check_graph(264)
    finally:c.mesh.setup=original
    assert c.pairs==c.orbits and W<=c.edges
    c.allowed.clear()
    f.lowdet();geometry();price.validate()

def verify(path):
    w=decode(lzma.decompress(Path(path).read_bytes()))
    assert set(w)=={'D','L','settings','cut','bits','factors'}
    assert w['D'] in (6,8) and w['L']==9 and w['settings']=={}
    assert all(all(type(x) is int for x in t) and len(t)==3 for t in w['cut'])
    boxes=base_intervals()
    for i,j,z in w['cut']:
        assert (i,j) in {(0,6),(19,21),(3,9),(6,13),(11,19)}
        l,h=boxes[i,j]
        y=Q(abs(z),1000)
        assert l<y<h
        boxes[i,j]=(y,h) if z>0 else (l,y)
    # The inherited reader expects a tenth Legendre block. Give it zero weight.
    w['factors'].insert(2*22+len(W)+9,[])
    w.update(row=264,profile='spokes',gates=0,rims=0,
             four=dict(join=2,compounds="2",endpoints=True,sign=True,rank=True,rich="A"))
    c.Checker.root_data.cache_clear()
    with tempfile.TemporaryDirectory() as d:
        raw=Path(d)/'data.xz'
        raw.write_bytes(lzma.compress(canonical(w),preset=0))
        obj=Double(raw,264,False)
    obj.ranges=boxes
    obj.initialize()
    obj.fixed_angles()
    obj.legendre()
    obj.roots()
    obj.local_tests()
    obj.projections()
    assert next(obj.factors,None) is None
    assert all(type(v) in (int,Q) for v in obj.residual.values())
    loss=sum(abs(v) for i,v in obj.residual.items() if i!=-1)
    bound=Q(obj.residual[-1]-loss)/obj.unit
    print(Path(path).name,'cuts',w['cut'],'degree',w['D'],'bound_floor_16',bound*10**16//1,
          'loss_ceil_16',-(-loss*10**16//obj.unit),flush=True)
    return w['cut'],bound

def replay():
    """Discharge both closed halves of the contact interval."""
    outputs=[]
    start()
    assert base_intervals()[0,6]==(Q(475,1000),Q(795,1000))
    for tag,side in [('lo8',-550),('hi8',550)]:
        cut,bound=verify(HERE/(tag+'.qx'))
        assert cut==[[0,6,side]] and bound>c.upper
        outputs.append(bound)
    print('PASS 264, weak {(3,11),(8,15)}, minimum_floor_16',min(outputs)*10**16//1,flush=True)

if __name__=='__main__':
    if len(sys.argv)==1:replay()
    else:
        start()
        for path in sys.argv[1:]:
            assert verify(path)[1]>c.upper
