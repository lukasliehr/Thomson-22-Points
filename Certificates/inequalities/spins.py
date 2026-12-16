"""Numerical prototype for O(3)-covariants of degree three."""
from globalmom import *
from merges import Merge
class Spins(Global):
    @lru_cache(None)
    def three(self,e,f,h):
        # E [t_e t_f t_h] in unnormalized coordinates
        if e[0]==e[1]:return self.prod(*f,*h)
        if f[0]==f[1]:return self.prod(*e,*h)
        if h[0]==h[1]:return self.prod(*e,*f)
        e,f,h=min(tuple(sorted((move(e,g),move(f,g),move(h,g)))) for g in group)
        if e==h:
            v=normed(e,0,0,1)
            return many(*(scale(self.pair(e,0,r),z) for (r,),z in mul(v,v,v).items()))
        if len(set(e+f+h))==3:
            t=tuple(sorted(set(e+f+h)));r=rep(t)
            T=self.tri[r]
            g=next(p for p in group if move(t,p)==r)
            U=T.norm[0,0,0]
            V=[U[T.E.index(move(x,g))] for x in (e,f,h)]
            return T.eval((0,0,0),mul(*V))
        k=(e,f,h)
        if k not in self.hi:self.hi[k]=unit(self.new())
        return self.hi[k]
    @lru_cache(None)
    def spin(self,u,v,k):
        i,j=u;a,b=v
        if k==1:return self.three(u,v,(i,a))
        A0=self.three((i,a),(i,a),(j,b))
        B0=self.three((i,a),(i,b),(j,a))
        C0=self.three(u,v,(i,a))
        D0=self.prod(i,j,i,b)
        E0=self.prod(a,b,j,a)
        F0=self.t(j,b)
        if k==3:
            return scale(many(scale(A0,5),scale(B0,10),scale(C0,-4),scale(D0,-2),scale(E0,-2),scale(F0,-1)),1/15)
        assert k==2
        # det(i,j,a)det(a,b,i) = det [[i.a,i.b,1],[j.a,j.b,i.j],[1,a.b,i.a]]
        # = A - C - B + D + E - F
        return scale(many(scale(A0,2),scale(B0,-2),scale(C0,-1),D0,E0,scale(F0,-1)),.5)
    def second(self,e,w):
        if sum(e)!=3:return super().second(e,w)
        x,y,z=[edge(*(w[r] for r in E6[j])) for j,s in enumerate(e) for _ in range(s)]
        k=min(tuple(sorted((move(x,g),move(y,g),move(z,g)))) for g in group)
        if k not in self.hi:return
        t=self.hi[k]
        if len({x,y,z})==2:
            if x!=y:x,y,z=y,z,x
            assert x==y
            a,b=dom0(x,0);d,f=dom0(z,0)
            c=(a+b)*.5;r=(b-a)*.5
            m=(d+f)*.5;s=(f-d)*.5
            R=many(t,scale(self.two(x,z),-2*c),scale(self.two(x,x),-m),scale(self.t(*x),2*c*m),scale(self.t(*z),c*c),unit(c=-c*c*m))
            S=scale(sub(self.t(*z),unit(c=m)),1/s)
            return sub(scale(R,2/(r*r*s)),S)
        M=[(a+b)*.5 for a,b in (dom0(e,0) for e in (x,y,z))]
        U=[(b-a)*.5 for a,b in (dom0(e,0) for e in (x,y,z))]
        a,b,c=M
        R=many(t,scale(self.two(x,y),-c),scale(self.two(x,z),-b),scale(self.two(y,z),-a),
               scale(self.t(*x),b*c),scale(self.t(*y),a*c),scale(self.t(*z),a*b),unit(c=-a*b*c))
        return scale(R,1/(U[0]*U[1]*U[2]))
    def simple(self):
        super().simple()
        self.hi={}
        sel=os.getenv('SPINEDGES','5,9,13,15')
        edges={ORD[int(i)] for i in sel.split(',')} if sel!='all' else {e for e in orbits if e in E0}
        for c in characters():
            for z in os.getenv('SPINS','123'):
                k=int(z)
                B=[(j,j) for j in vertices] if k!=2 else []
                U=sorted({min((g[i],g[j]) for g in group) for i in V for j in V if i!=j and rep(edge(i,j)) in edges})
                basis={}
                for y in B+U:
                    w=defaultdict(int)
                    for g,p in c.items():w[tuple(g[v] for v in y)]+=p
                    if any(w.values()):basis[y]=w
                L=list(basis)
                if not L:continue
                self.block(len(L),('spin3',k,tuple(c.values())))
                for a,i in enumerate(L):
                    for b,j in enumerate(L[:a+1]):
                        r={}
                        for h,v in basis[j].items():
                            if v:addto(r,self.spin(i,h,k),v/len(group))
                        self.row(a,b,r)
    hinge=Merge.hinge
