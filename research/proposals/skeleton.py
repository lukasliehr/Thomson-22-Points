"""Simultaneous scalar, alternating and traceless matrix lifts of pair coordinates."""
from tensor import *
Sel=sorted(E0)
class Skeleton(Plus):
    @lru_cache(None)
    def two(self,e,f):
        i,j=e;k,l=f
        if i in f:return self.M(i,j,k+l-i)
        if j in f:return self.M(j,i,k+l-j)
        r=min(tuple(sorted((move(e,g),move(f,g)))) for g in group)
        if r not in self.aux:self.aux[r]=unit(self.new())
        return self.aux[r]
    def prod(self,i,j,k,l):
        if i==j:return self.t(k,l)
        if k==l:return self.t(i,j)
        return self.two(edge(i,j),edge(k,l))
    def addtensor(self):
        self.aux={}
        sel=Sel
        B=os.environ.get('BLOCKS','012')
        if '0' in B:
            self.block(1+len(sel),('scalar',))
            self.row(0,0,unit())
            for y,e in enumerate(sel):
                self.row(1+y,0,self.t(*e))
                for z,f in enumerate(sel[:y+1]):self.row(1+y,1+z,self.two(e,f))
        if '1' in B:
            self.block(len(sel),('skew',))
            for y,(i,j) in enumerate(sel):
                for z,(k,l) in enumerate(sel[:y+1]):
                    self.row(y,z,sub(self.prod(i,k,j,l),self.prod(i,l,j,k)))
        if '2' in B:
            self.block(N+len(sel),('ten',))
            for j in V:
                for k in range(j+1):self.row(j,k,sub(self.M(j,k,k),unit(c=Q(1,3))))
            for y,(i,j) in enumerate(sel):
                for k in V:self.row(N+y,k,sub(self.M(k,i,j),scale(self.t(i,j),Q(1,3))))
                for z,(k,l) in enumerate(sel[:y+1]):
                    s=many(scale(self.prod(i,k,j,l),Q(1,2)),scale(self.prod(i,l,j,k),Q(1,2)),scale(self.prod(i,j,k,l),-Q(1,3)))
                    self.row(N+y,N+z,s)
        if 's' in B:super().addtensor()
