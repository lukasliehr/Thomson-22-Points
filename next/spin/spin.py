from preamble import *
from spfaces import *
import refine
class Spin(Hybrid):
    def facegrams(self,T):
        super().facegrams(T)
        if os.getenv("REFINE"):refine.facecharge(self,T)

    @lru_cache(None)
    def t(self,i,j):
        if i==j:return unit()
        e=edge(i,j);lo,hi=dom0(e,0)
        return many(unit(c=(lo+hi)*Q(1,2)),scale(self.pair(e,0,1),(hi-lo)*Q(1,2)))
    @lru_cache(None)
    def M(self,i,j,k):
        # t_ij t_ik
        e=edge(i,j);f=edge(i,k)
        if j==k:
            u=normed(e,0,0,1)
            return many(*(scale(self.pair(e,0,r),z) for (r,),z in square(u).items()))
        t=tuple(sorted((i,j,k)))
        if t not in self.tri:return self.outside(i,*sorted((j,k)))
        T=self.tri[t]
        U=T.norm[0,0,0]
        return T.eval((0,0,0),mm(U[T.E.index(e)],U[T.E.index(f)]))
    @lru_cache(None)
    def outside(self,i,j,k):
        return unit(self.new())
    def vec(self,i,j,k):
        if i==k or j==k:return {}
        p=tuple(sorted((i,j,k)))
        if p not in self.signed:self.signed[p]=unit(self.new())
        s=1 if (i-j)*(j-k)*(k-i)>0 else -1
        return scale(self.signed[p],s)
    def anchor(self):
        for t,T in self.tri.items():
            if not T.face:continue
            i,j,k=t
            U=T.norm[0,0,0]
            sq=det(*U)
            # d>= (d^2+mn)/(m+n) on [m,n].
            r=scale(self.vec(i,j,k),1 if ori[i,j]==k else -1)
            for weak,J in enumerate([T.all]+T.weak):
                mn=Q(213 if weak else 328,1000)
                mx=Q(8,10)
                P=scale(many(sq,const(mn*mx)),1/(mn+mx))
                for x,v in P.items():addto(r,J[x],-v)
            self.block(1,('anch',t));self.row(0,0,r)
    def spin(self):
        self.signed={}
        typ=int(os.environ.get("SPIN","1"))
        if os.getenv("ROOTS"):self.roots()
        for i in vertices:
            nb=[j for j in V if A[i][j]]
            self.block(1+len(nb),('scalar',i))
            self.row(0,0,unit())
            for y,j in enumerate(nb):
                self.row(1+y,0,self.t(i,j))
                for z,k in enumerate(nb[:y+1]):self.row(1+y,1+z,self.M(i,j,k))
            if typ>=1:
                self.block(N+len(nb),('vec',i))
                for j in V:
                    for k in range(j+1):self.row(j,k,self.t(j,k))
                for y,j in enumerate(nb):
                    for k in V:self.row(N+y,k,self.vec(i,j,k))
                    for z,k in enumerate(nb[:y+1]):self.row(N+y,N+z,sub(self.t(j,k),self.M(i,j,k)))
            if typ>=2:
                self.block(N+len(nb),('ten',i))
                for j in V:
                    for k in range(j+1):self.row(j,k,sub(self.M(j,k,k),unit(c=Q(1,3))) if j!=k else unit(c=Q(2,3)))
                for y,j in enumerate(nb):
                    for k in V:self.row(N+y,k,sub(self.M(k,i,j) if k not in (i,j) else self.t(i,j),scale(self.t(i,j),Q(1,3))))
                    for z,k in enumerate(nb[:y+1]):self.row(N+y,N+z,many(scale(self.t(j,k),Q(1,2)),scale(self.M(i,j,k),Q(1,6))))
        if os.getenv("REFINE"):refine.globe(self)
        elif typ>=1:self.anchor()
        if typ>=2:
            for t in choose(V,3):
                if t in self.tri:continue
                for i,k,j in [(t[0],t[1],t[2]),(t[1],t[2],t[0]),(t[2],t[0],t[1])]:
                    if not A[k][j]:continue
                    self.block(3,('pair',i,k,j))
                    self.row(0,0,unit())
                    self.row(1,0,self.t(i,k));self.row(2,0,self.t(i,j))
                    self.row(1,1,self.M(i,k,k));self.row(2,2,self.M(i,j,j))
                    self.row(2,1,self.M(i,k,j))

