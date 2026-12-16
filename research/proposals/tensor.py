from cases import *
from functools import lru_cache
class Plus(Hybrid):
    @lru_cache(None)
    def t(self,i,j):
        if i==j:return unit()
        e=edge(i,j);lo,hi=dom0(e,0)
        return many(unit(c=(lo+hi)*Q(1,2)),scale(self.pair(e,0,1),(hi-lo)*Q(1,2)))
    @lru_cache(None)
    def M(self,i,j,k):
        if i==j:return self.t(i,k)
        if i==k:return self.t(i,j)
        if j==k:
            e=edge(i,j)
            u=normed(e,0,0,1)
            return many(*(scale(self.pair(e,0,r),z) for (r,),z in square(u).items()))
        T,u,v=self.tripledata(i,j,k);s=(0,0,0)
        return T.eval(s,mm(T.norm[s][u],T.norm[s][v]))
    def addtensor(self):
        for i in vertices:
            nb=[j for j in V if j!=i]
            self.block(N+len(nb),('ten',i))
            for j in V:
                for k in range(j+1):self.row(j,k,sub(self.M(j,k,k),unit(c=Q(1,3))))
            for y,j in enumerate(nb):
                for k in V:self.row(N+y,k,sub(self.M(k,i,j),scale(self.t(i,j),Q(1,3))))
                for z,k in enumerate(nb[:y+1]):self.row(N+y,N+z,many(scale(self.t(j,k),Q(1,2)),scale(self.M(i,j,k),Q(1,6))))
    def simple(self):
        super().simple()
        self.addtensor()
