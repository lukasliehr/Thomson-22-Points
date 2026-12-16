"""Directed opening forces for the numerical proposal."""
import json,sys,os
from pathlib import Path
from itertools import permutations
import numpy as np
from scipy import sparse
from numpy.polynomial import Chebyshev as C
from numpy.polynomial.chebyshev import chebvander,chebval
from scipy.optimize import linprog
import support
from warm import embedding
import reduced
from config import group,A,case,pairs

def orbits():
    seen=set()
    for i,j in permutations(range(22),2):
        if (i,j) in seen or not (A[i]>>j&1):continue
        row=sorted({(p[i],p[j]) for p in group})
        seen.update(row)
        yield row

def edge(i,j):return tuple(sorted([i,j]))

def approx(lo,hi,t0,D,L):
    x=C([(lo+hi)/2,(hi-lo)/2])
    R=round(np.sqrt(2-2*t0)*1.e7)/1.e7
    tau=1-R*R/2
    def h(v):
        r=np.sqrt(2-2*x(v))
        return 2*(2*R**3+4*r*R**2+6*r*r*R+3*r**3)/(r**3*R**5*(r+R)**2)
    g=np.linspace(-1,1,1001)
    w=(.005+np.exp(-.5*((x(g)-t0)/.055)**2))*(x(g)-tau)**2
    q=chebvander(g,D-4); b=chebvander(g,L-2)
    a=np.block([[q,-b],[-q,-b]])
    r=np.r_[h(g),-h(g)]
    obj=np.r_[np.zeros(D-3),w@b]
    res=linprog(obj,A_ub=a,b_ub=r,bounds=(None,None),options={'threads':1})
    if not res.success:raise RuntimeError(res.message)
    c=res.x
    q=C(np.round(c[:D-3],11))
    b=C(np.round(c[D-3:],11))
    t=np.linspace(-1,1,100001)
    b=b+max(0,(np.abs(h(t)-q(t))-b(t)).max())+0.000005
    b=C(np.round(b.coef,10))
    p=R**-3+3*R**-5*(x-tau)+(x-tau)**2*q
    e=(x-tau)**2*b
    return (p,e,dict(R=round(R*1.e7),q=[round(v*1.e11) for v in q.coef],b=[round(v*1.e10) for v in b.coef]))
def make(key,D,cfg):
    config,m=support.make(key,D,cfg)
    old=m.npsd; rows=[];cols=[];coefs=[]
    info={}
    G=embedding()
    pol={};data={}
    cache={}
    for i,j in pairs:
        t=np.mean([G[p[i],p[j]] for p in group])
        ll,hh=m.bounds[i,j]
        w=(ll,hh,round(t,5))
        if w not in cache:cache[w]=approx(*w,D,m.Dm)
        p,e,desc=cache[w]
        x=C([(ll+hh)/2,(hh-ll)/2])
        data[f'{i},{j}']=desc
        lo,hi=m.eq_by[f'M_{i}_{j}']['sbox'];n=2*m.Dm+2
        y=np.cos((np.arange(n)+.5)*np.pi/n)
        r=(lo+hi)/2+(hi-lo)*y/2
        T=chebvander(y,n-1).T/n;T[1:]*=2
        w=1-r*r/2
        pol[i,j]=(x,p,p*x,T@(r*e((2*w-ll-hh)/(hh-ll))),T@((1+w)*.5))
    Path(cfg['name']+'.force').write_text(json.dumps(data))
    for k0,orb in enumerate(orbits()):
        for sign in (-1,1):
            ident=200+2*k0+(sign>0)
            col=m.npsd-old
            m._newpsd('opener%d'%ident,1,kind='zonal',deg=ident)
            def add(row,x):
                if abs(x)>1e-14:
                    rows.append(row);cols.append(col);coefs.append(x/len(orb))
            for i,j in orb:
                v=pol[edge(i,j)][0]
                for k in range(22):
                    if i==k:continue
                    a,b=edge(i,k)
                    u,p,up,e,h=pol[a,b]
                    off=m.eq_by[f'M_{a}_{b}']['off']
                    for z,c in enumerate(-sign*h if k==j else e):add(off+z,c)
                    if k==j:continue
                    w=pol[edge(j,k)][0]
                    t=sorted((i,j,k))
                    off=m.eq_by['T_'+'_'.join(map(str,t))]['off']
                    iu,iv,iw=[2-t.index(b) for b in (j,k,i)]
                    for ax,P,V,sg in [(iw,p,w,-sign),(iv,up,v,sign)]:
                        for a1,c1 in enumerate(P.coef):
                            for a2,c2 in enumerate(V.coef):
                                exp=[0]*3
                                exp[iu]=a1;exp[ax]=a2
                                add(off+m.rowid[tuple(exp)],sg*c1*c2)
    B=sparse.coo_matrix((coefs,(rows,cols)),shape=(m.neq,m.npsd-old))
    m.BP=sparse.hstack([m.BP,B],format='csr')
    m.cpsd=np.r_[m.cpsd,np.zeros(m.npsd-old)]
    return config,m
def install():
    reduced.make=make
    reduced.lift=support.lift
    reduced.tocert=support.save
