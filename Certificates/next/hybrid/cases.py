"""Global single-box star relaxation with explicit weak-state face decomposition."""
import state as s
from state import *
E0=active
old_dom=dom
ORD=sorted(e for e in orbits if e in E0 and min(deg[i] for i in e)>4)
ACTIVE=set(ORD)
def dom0(e,flag):
    if e in E0:return (l if rep(e) in ACTIVE else a),b
    lo,hi=old_dom(e,flag)
    C=neigh[e]
    for k in range(1,len(C)+1):
        vv=sorted([sum(a if rep(edge(i,j)) not in ACTIVE else l for i in e) for j in C],reverse=True)
        lo=max(lo,sum(vv[:k])**2/(2*k*(1+(k-1)*b))-1)
    return lo,hi
faces={t for t in choose(V,3) if all(e in E0 for e in choose(t,2))}
class Hybrid(Model):
    def __init__(self,D,L=10,cap=100,skip=0):
        s.active=set();s.dom=dom0
        super().__init__(D,L,cap,skip)
        self.Df=int(os.getenv("DF","4"))
        self.mode=int(os.getenv("STYLE","0"))
        self.side={};self.W={};self.slope=defaultdict(list)
        mids=(a+l)*Q(1,2);rs=(a-l)*Q(1,2)
        midg=(b+l)*Q(1,2);rg=(b-l)*Q(1,2)
        y=many(const((mids-midg)/rg,k=1),scale(axis(0,k=1),rs/rg))
        P=[const(k=1),y]
        for j in range(2,self.Df+1):P.append(sub(scale(mm(y,P[-1]),2),P[-2]))
        for e in orbits:
            if e not in ACTIVE:continue
            for j in range(self.Df+1):self.W[e,j]=self.new()
            self.O[e]=self.W[e,0]
            self.side[e]={}
            for j,v in enumerate(P):
                self.side[e][j]={self.W[e,r]:w for (r,),w in v.items()}
        for t,T in self.tri.items():
            T.face=t in faces
            if T.face:self.setup(T)
    def setup(self,T):
        t=T.t;T.weak=[];U=T.norm[(0,0,0)]
        T.sidepolys=[]
        for i,e in enumerate(T.E):
            E=rep(e);J={}
            if E not in ACTIVE:
                T.weak.append({exp:{} for exp in exps(self.Df)})
                continue
            for exp in exps(self.Df):
                if sum(exp)==exp[i]:J[exp]=self.side[E][exp[i]]
                else:J[exp]=unit(self.new())
            T.weak.append(J)
            j,k=[v for v in range(3) if v!=i]
            q=many(const(),U[i],scale(U[j],-1),scale(U[k],-1))
            p=sub(U[j],U[k])
            if self.mode==0:P=many(q,scale(square(q),-Q(3,4)),scale(square(p),Q(3,5)))
            else:P=many(q,scale(square(square(p)),Q(66,100)))
            row={}
            for x,v in P.items():addto(row,J[x],v)
            self.slope[E].append(row)
        T.all={exp:sub(T.link[(0,0,0),exp],many(*(d[exp] for d in T.weak))) for exp in exps(self.Df)}
    def simple(self):
        W={j:pair_mult[e] for e,j in self.O.items()}
        for v,z in [(1,1),(-1,6)]:
            ordinary=W
            self.block(1,("count",v));self.row(0,0,scale(sub(ordinary,unit(c=z)),v))
        for i in vertices:
            S=many(*(unit(self.O[rep(edge(i,j))]) for j in V if A[i][j] and rep(edge(i,j)) in ACTIVE))
            if not S:continue
            self.block(1,("star",i));self.row(0,0,sub(unit(c=deg[i]-4),S))
        for e in self.O:
            for sign in (-1,0,1):
                order=self.Df//2-int(sign!=0)
                self.block(order+1,('weak',e,sign))
                for i,j,cfs in weight(order,1,many(const(k=1),scale(axis(0,k=1),sign))):
                    self.row(i,j,{self.W[e,z]:c for (z,),c in cfs.items()})
            r={}
            for t,T in self.tri.items():
                if not T.face:continue
                for j,q in enumerate(T.E):
                    if rep(q)!=e:continue
                    mult=sum(move(t,g)==t for g in group)
                    U=T.norm[(0,0,0)]
                    i,k=[p for p in range(3) if p!=j]
                    d=many(const(),U[j],scale(U[i],-1),scale(U[k],-1));p=sub(U[i],U[k])
                    if self.mode==0:G=many(d,scale(square(d),-Q(3,4)),scale(square(p),Q(3,5)))
                    else:G=many(d,scale(square(square(p)),Q(66,100)))
                    for x,v in G.items():addto(r,T.weak[j][x],v*Q(len(group),mult*pair_mult[e]))
            self.block(1,("slope",e));self.row(0,0,r)
        if os.getenv("ANGLE","0")=="1":
            from angles import impose
            impose(self)
    def facegrams(self,T):
        U=T.norm[(0,0,0)]
        n=self.Df//2
        for i,J in enumerate([T.all]+T.weak):
            if i and rep(T.E[i-1]) not in ACTIVE:continue
            flags=[("x",n,const())]
            for j in range(3):
                lo,hi=(a,b) if not i else ((l,a) if j==i-1 else (rim,b))
                flags.extend([(f'lo{j}',n-1,scale(sub(U[j],const(lo)),4)),(f'hi{j}',n-1,scale(sub(const(hi),U[j]),4))])
            W=[scale(sub(p,const(h*h)),1/(1-h*h)) for p in U]
            flags.append(('H',n-2,det(*W)))
            for key,order,p in flags:
                if order<0:continue
                self.block(len(exps(order)),('face',T.t,i,key),('local',T.t))
                for r,z,expr in weight(order,3,p):
                    row={}
                    for y,c in expr.items():addto(row,J[y],c)
                    self.row(r,z,row)
    def build(self):
        self.simple();self.zonal();self.roots();self.minors()
        for T in self.tri.values():
            T.grams()
            if T.face:self.facegrams(T)
