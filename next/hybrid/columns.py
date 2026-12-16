"""Upper bounds for shared moment columns, before allocating a dense Hessian."""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations as choose
import mesh

@lru_cache(None)
def support(x,y,u,v):
    # The power of the opposite axis in Q_k is at most k. At opposite
    # degree z the two other degrees are at most x-z and y-z.
    out=set()
    for z in range(min(x,y)+1):
        for a in range(x-z+1):
            for b in range(y-z+1):
                if (a>0)+(b>0)+(z>0)<2:continue
                q=[z]*3;q[u]=a;q[v]=b
                out.add(tuple(q))
    return frozenset(out)

class Plan:
    def __init__(self,row):
        A,self.group=mesh.setup(row)
        self.A=A
        self.C={e:[i for i in mesh.V if A[e[0]][i] and A[e[1]][i]] for e in mesh.pairs}
        self.vertices=sorted(set(min(g[i] for g in self.group) for i in mesh.V))
        representative=lambda t:min(mesh.move(t,g) for g in self.group)
        self.tmap={t:representative(t) for t in choose(mesh.V,3)}
        orbits=set(map(representative,mesh.pairs))
        valid=lambda i,j:A[i][j] and min(sum(A[i]),sum(A[j]))>4
        self.faces={t for t in set(self.tmap.values()) if all(A[i][j] for i,j in choose(t,2))}
        self.base=5*sum(valid(*e) for e in orbits)
        self.base+=7*sum(valid(i,j) for t in self.faces for i,j in choose(t,2))
        self.pairs=len(orbits)
        self.routes=defaultdict(list)
        for i in self.vertices:
            for j,k in choose([z for z in mesh.V if z!=i],2):
                t=tuple(sorted((i,j,k)));r=self.tmap[t]
                g=next(g for g in self.group if mesh.move(t,g)==r)
                u,v=2-r.index(g[k]),2-r.index(g[j])
                self.routes[i].append((r,u,v,j,k))

    def estimate(self,D,profile,angle=False):
        z=defaultdict(set)
        for i in mesh.selected(self.vertices,self.A,profile):
            cap={j:max([0]+[k for k in range(1,D//2+1)
                              if mesh.eligible(profile,i,j,k,0,self.A,self.C)])
                 for j in mesh.V if j!=i}
            for r,u,v,j,k in self.routes[i]:
                if cap[j] and cap[k]:
                    z[r].update(support(cap[j],cap[k],u,v))
        if angle:
            allmixed=(D+1)*(D+2)*(D+3)//6-1-3*D
            count=sum(len(x) for r,x in z.items() if r not in self.faces)+len(self.faces)*allmixed
        else:count=sum(map(len,z.values()))
        return self.base+self.pairs*max(D,10)+count

    def choose(self,D,limit,angle=False):
        # Prefer an unrestricted radial/angular basis, then increasingly
        # sparse endpoint sets. The limit concerns only the dense core.
        for profile in ('full','trim','near','blend','low','wedge','thin'):
            n=self.estimate(D,profile,angle)
            if n<=limit:return profile,n
        for k in range(len(self.vertices)-1,len(self.vertices)*2//3,-1):
            profile=f'thin@{k}'
            n=self.estimate(D,profile,angle)
            if n<=limit:return profile,n
        for k in range(len(self.vertices),0,-1):
            profile=f'spokes@{k}'
            n=self.estimate(D,profile,angle)
            if n<=limit:return profile,n
        return None,n

if __name__=="__main__":
    import sys
    for row in map(int,sys.argv[1:]):
        p=Plan(row)
        for D in (4,6,8):
            estimates={key:p.estimate(D,key) for key in ('full','trim','blend','near','thin','spokes','thin@16','near@6')}
            print(row,len(p.group),D,estimates,p.choose(D,14000))
