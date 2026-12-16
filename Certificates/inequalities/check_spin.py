"""Third-order tensor tests using global covariance and selected directed edges."""
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from inequalities.check_global import *
from inequalities.check_fixed import evaluate as singleton

class Spin(Global):
    def initialize(self):
        super().initialize()
        self.cubic={}
        self.sel=sorted(c.allowed)
        assert self.sel==[(0,6),(1,8),(3,9),(6,13)]

    def key3(self,terms):
        return min(tuple(sorted(c.move(e,g) for e in terms)) for g in c.group)

    def three(self,e,f,h):
        terms=[x for x in (e,f,h) if x[0]!=x[1]]
        if len(terms)<=1:return self.pair(terms[0] if terms else ())
        if len(terms)==2:return self.two(*terms)
        x,y,z=key=self.key3(terms)
        if key in self.cubic:return self.cubic[key]
        if x==z:
            m,r=self.coords[x]
            p=add(constant(m,1),scale(c.axis(0,n=1),r))
            v=add(*(scale(self.pair_moments[x][k],w)
                    for (k,),w in times(p,times(p,p)).items()))
        elif len(set(x+y+z))==3:
            t=tuple(sorted(set(x+y+z)))
            tr=c.rep(t)
            g=next(p for p in c.group if c.move(t,p)==tr)
            E,U,X=self.triples[tr]
            a,b,d=(U[E.index(c.move(v,g))] for v in key)
            v=add(*(scale(X[k],w) for k,w in times(a,times(b,d)).items()))
        else:
            assert len(set(x+y+z))==4
            v=self.new()
        self.cubic[key]=v
        return v

    def third(self,exp,E):
        terms=[e for i,e in enumerate(E) for _ in range(exp[i])]
        if self.key3(terms) not in self.cubic:return self.new()
        # Expand the product directly in ordinary powers, including T2 if needed.
        poly={():Q(1)}
        for e,p in zip(E,exp):
            if p==0:continue
            m,r=self.coords[c.rep(e)]
            assert p in (1,2)
            v=[-m/r,1/r] if p==1 else [2*m*m/(r*r)-1,-4*m/(r*r),2/(r*r)]
            poly={a+(e,)*j:x*y for a,x in poly.items() for j,y in enumerate(v)}
        out={}
        for term,w in poly.items():
            value=self.three(*(term+((0,0),)*(3-len(term))))
            addto(out,value,w)
        return out

    def spin(self,d,e,f):
        i,j=e
        a,b=f
        C=self.three(e,f,(i,a))
        if d==1:return C
        A=self.three((i,a),(i,a),(j,b))
        B=self.three((i,a),(i,b),(j,a))
        D=self.two((i,j),(i,b))
        E=self.two((a,b),(j,a))
        F=self.pair((j,b))
        if d==2:
            return scale(add(scale(A,2),scale(B,-2),scale(C,-1),D,E,scale(F,-1)),Q(1,2))
        assert d==3
        return scale(add(scale(A,5),scale(B,10),scale(C,-4),scale(D,-2),scale(E,-2),scale(F,-1)),
                     Q(1,15))

    def legendre(self):
        super().legendre()
        directed=sorted({min((g[i],g[j]) for g in c.group)
                         for i in c.V for j in c.V if i!=j and c.rep(c.edge(i,j)) in self.sel})
        for chi in characters():
            for kind in (1,2,3):
                start=[] if kind==2 else [(i,i) for i in c.vertices]
                rows=[]
                for e in start+directed:
                    image=Counter()
                    for g,s in chi.items():image[tuple(g[v] for v in e)]+=s
                    if any(image.values()):rows.append((e,image))
                def entry(i,j):
                    out={}
                    for y,s in rows[j][1].items():
                        if s:addto(out,self.spin(kind,rows[i][0],y),Q(s,len(c.group)))
                    return out
                self.block(len(rows),entry)

def checked_strong():
    known=set()
    for name,e in [('fix3',(0,3)),('fix2d6',(0,2))]:
        row,bound,weak,ban,mask,k,group=singleton(ROOT/'inequalities/proofs'/f'{name}.qx')
        assert row==12279 and weak=={e} and not ban and not mask and k==0
        known.update(c.move(e,g) for g in group)
    return known

def verify(path,known):
    needed={(0,2),(4,12),(14,15),(17,21),(0,3),(4,5),(15,20),(16,21)}
    assert needed<=known
    row,bound=evaluate(path,model=Spin,extra=needed)
    assert row==12279
    return row,bound

if __name__=='__main__':
    f.cut()
    known=checked_strong()
    assert len(sys.argv)>1
    for p in sys.argv[1:]:verify(p,known)
