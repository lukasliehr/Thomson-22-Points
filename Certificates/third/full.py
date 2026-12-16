from hinge import *
from shells import resolution
class Full(Hinge):
    def __init__(self,*args):
        self.split={}
        super().__init__(*args)
        if not int(os.getenv("LEVEL","0")):return
        edges={e for e in orbits if e in E0}
        def faces():
            for t,T in self.tri.items():
                if T.face:yield t,T.E,{j:J for j,J in enumerate(T.weak) if rep(T.E[j]) in self.O}
        allow={e:[unit(self.W[e,j]) for j in range(5)] for e in self.O}
        tot={e:[self.pair(e,0,j) for j in range(20)] for e in edges}
        boxes={e:dom0(e,0) for e in edges}
        self.split,self.updated=resolution(edges,Q,rep,group,move,allow,faces(),tot,boxes,lambda:unit(self.new()),int(os.getenv("LEVEL","0")))
        for T in self.tri.values():
            for i,e in enumerate(T.E):
                if rep(e) not in self.updated:continue
                for j in range(5,self.D+1):T.link[(0,0,0),tuple(j if q==i else 0 for q in range(3))]=self.updated[rep(e)][j]
        self.c={}
        for e in orbits:
            for j,z in enumerate(lower(*dom0(e,0),19)):addto(self.c,self.pair(e,0,j),z*pair_mult[e])
    def pair(self,e,state,j):
        if self.split and rep(e) in self.updated:return self.updated[rep(e)][j]
        return super().pair(e,state,j)
    def minors(self):
        for e in orbits:
            if os.environ.get("GATES")=="1" and e not in E0:
                import gate
                mom=[self.pair(e,0,j) for j in range(6)]
                mass={k:unit(j) for k,j in self.O.items()}
                for q,v in enumerate(gate.blocks(e,A,neigh,rep,mass,mom,lambda:unit(self.new()),dom0(e,0),Q)):
                    self.block(len(v),('loss',e,q),('minor',e))
                    for i,row in enumerate(v):
                        for j,z in enumerate(row):self.row(i,j,z)
            part=self.split.get(e,[(None,[self.pair(e,0,j) for j in range(20)])])
            for s,(box,X) in enumerate(part):
                for sign in (-1,1):
                    self.block(10,('minor',e,s,sign),('minor',e))
                    for i,j,p in weight(9,1,many(const(k=1),scale(axis(0,k=1),sign))):
                        r={}
                        for (z,),cf in p.items():addto(r,X[z],cf)
                        self.row(i,j,r)
