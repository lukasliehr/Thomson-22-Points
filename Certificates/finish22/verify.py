"""Rational comparisons for box subsets of the final two designations of 264."""
from pathlib import Path
import tempfile
import lzma
import sys
if not __debug__: raise RuntimeError('Assertions required')
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
sys.path.insert(0,str(ROOT/'third'))
from geometry.verify import Conditional,geometry,c,f,Q
from verify4 import I,P,B1,U1,support,determinant,face
from check import add,addto,scale,sub,axis,constant,exponents,times
from transport import decode,canonical
import price

B=(8,15)
A=(3,11)
def edge_intervals(weak,cuts):
    T=c.edges
    G=T-weak
    N=[{j for j in c.V if i!=j and c.edge(i,j) in G} for i in c.V]
    sides={c.edge(i,k)for e in weak for k in c.C[e] for i in e}
    assert not sides&weak
    boxes={}
    for e in T:
        boxes[e]=(c.low,c.a) if e in weak else (c.rim if e in sides else c.a,c.b)
    # Box cuts in thousandths. Each is a hypothesis discharged in the cover.
    for e,(l,h) in cuts.items():
        assert e in T and boxes[e][0]<=l<h<=boxes[e][1]
        boxes[e]=(l,h)
    for i,j in c.pairs:
        e=i,j
        if e in T:continue
        n=len(N[i]&N[j])
        hi=c.a if n>=2 else Q(435,1000) if n==1 else Q(115,1000)
        via=sorted((sum(boxes[c.edge(v,k)][0]for v in e) for k in c.C[e]),reverse=True)
        lo=Q(-1)
        for k in range(1,len(via)+1):
            lo=max(lo,sum(via[:k])**2/(2*k*(1+(k-1)*c.b))-1)
        boxes[e]=(lo,hi)
    return boxes

class Fixed(Conditional):
    def interval(self,e):return self.boxes[e]
    def angles_fixed(self):
        def faces():
            for t,(E,U,X) in self.triples.items():
                if not set(E)<=c.edges:continue
                j=next((k for k,e in enumerate(E) if e in self.W),None)
                yield t,E,tuple(self.boxes[e] for e in E),[(j,X)]
        for row in price.apply(Q,times,c.vertices,{c.rep(e)for e in self.W},c.rep,c.group,c.move,faces()):
            self.scalar(row)
    def final(self):
        for e in c.orbits:
            for sign in (-1,1):
                self.gram(self.pair_moments[e],add(constant(n=1),scale(axis(0,n=1),sign)),9,1)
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
        for e in c.orbits:
            if e not in c.edges:continue
            H=tuple((*e,*c.C[e]))
            assert face(H,(0,1,2)) and face(H,(0,1,3))
            if e in self.W:self.inserted(H)
            else:f.Four.patch(self,H)

    def inserted(self,H):
        E=[c.edge(H[i],H[j])for i,j in P]
        G=[[U1]*4 for _ in I]
        for k,(i,j) in enumerate(P):
            m,r=self.coords[c.rep(E[k])]
            G[i][j]=G[j][i]=add(constant(m,6),scale(B1[k+1],r))
        det=determinant(G)
        # Eliminate one coefficient using the zero four-point Gram determinant.
        pivot=max((p for p in det if len(support(p))==4 and sum(p)==4),key=lambda p:abs(det[p]))
        X={}
        for p in exponents(4,6):
            if p==pivot:continue
            L=support(p)
            if not L:q={-1:1}
            elif len(L)==2:
                k=P.index(L)
                q=self.pair_moments[c.rep(E[k])][p[k]]
            elif len(L)==3 and (face(H,L) or sum(p)<=2):
                t=tuple(sorted(H[i] for i in L))
                r=c.rep(t)
                edges,_,link=self.triples[r]
                perm=next(g for g in c.group if c.move(t,g)==r)
                fwd=[c.move(e,perm)for e in E]
                q=link[tuple(p[fwd.index(e)]for e in edges)]
            else:q=self.new()
            X[p]=q
        X[pivot]=add(*(scale(X[e],-v/det[pivot])for e,v in det.items()if e!=pivot))
        self.condition(G,E,True,X)

def setup(w):
    assert w['row']==264 and w['D'] in (4,6,8,10,12) and w['profile']=='spokes'
    W=set(map(tuple,w['weak']))
    assert W in ({B},{A,B}) and len(W)==len(w['weak'])
    assert all(all(type(j)is int for j in e)for e in W)
    assert all(len(entry)==4 and all(type(v)is int for v in entry)for entry in w['cuts'])
    cuts={(i,j):(Q(l,1000),Q(h,1000))for i,j,l,h in w['cuts']}
    assert len(cuts)==len(w['cuts'])
    c.check_graph(264)
    full=list(c.group)
    keep=[g for g in full if {c.move(e,g)for e in W}==W and
          {c.move(e,g):v for e,v in cuts.items()}==cuts]
    old=c.mesh.setup
    try:
        c.mesh.setup=lambda i:(c.A,keep)
        c.check_graph(264)
    finally:c.mesh.setup=old
    c.allowed.clear()
    c.Checker.root_data.cache_clear()
    return W,cuts,full

def evaluate(path):
    w=decode(lzma.decompress(Path(path).read_bytes()))
    W,cuts,full=setup(w)
    w['four']=dict(local=False,patches=[],join=2,compounds="2",endpoints=True,sign=True,rank=True,rich="A")
    assert set(w)=={'D','row','cuts','weak','bits','factors','profile','four'}
    boxes=edge_intervals(W,cuts)
    assert all(boxes[c.rep(e)]==q for e,q in boxes.items())
    f.lowdet()
    geometry()
    price.validate()
    with tempfile.TemporaryDirectory() as d:
        raw=Path(d)/'data.xz'
        raw.write_bytes(lzma.compress(canonical(w),preset=0))
        obj=Fixed(raw,264,False)
    obj.W=W;obj.boxes=boxes
    obj.initialize()
    obj.angles_fixed()
    obj.legendre()
    obj.roots()
    obj.final()
    assert next(obj.factors,None) is None
    assert all(type(v) in (int,Q) for v in obj.residual.values())
    loss=sum(abs(v)for i,v in obj.residual.items()if i!=-1)
    bound=Q(obj.residual[-1]-loss)/obj.unit
    def disp(x):return x*10**16//1
    print(Path(path).name,'bound16',disp(bound),'loss16',disp(loss/obj.unit),'cuts',w['cuts'],'weak',sorted(W),flush=True)
    return W,cuts,full,bound
if __name__=='__main__':
    f.cut()
    for arg in sys.argv[1:]:evaluate(arg)
