"""Numerical proposal for projected stationarity bounds on the mesh edges."""
import numpy as np
from numpy.polynomial import Chebyshev as C
from numpy.polynomial.chebyshev import chebvander
from scipy.optimize import linprog,minimize
from hinge import *
from itertools import permutations
def embedding():
    edges=np.array(A,float)
    I,J=np.triu_indices(22,1)
    g=np.array([dom0(e,0) for e in pairs],float)
    Y=np.linalg.eigh(np.diag(edges.sum(0))-edges)[1][:,1:4]
    Y/=np.linalg.norm(Y,axis=1,keepdims=True)
    for penalty in [5,30,200,1400,8000]:
        def loss(x):
            X=x.reshape(22,3)
            n=np.linalg.norm(X,axis=1,keepdims=True)
            P=X/n
            t=(P@P.T)[I,J]
            r=(2-2*t)**-.5
            d=t-np.clip(t,g[:,0]+.0001,g[:,1]-.0001)
            G=np.zeros((22,22))
            G[I,J]=G[J,I]=r**3+2*penalty*d
            b=G@P
            return r.sum()+penalty*d@d,((b-P*(P*b).sum(1)[:,None])/n).ravel()
        sol=minimize(loss,Y.ravel(),jac=True,method='BFGS',options={'gtol':1.e-10})
        Y=sol.x.reshape(22,3);Y/=np.linalg.norm(Y,axis=1,keepdims=True)
    return Y@Y.T
def approx(lo,hi,t0,D,L=16):
    x=C([(lo+hi)/2,(hi-lo)/2])
    R=round(np.sqrt(2-2*t0)*1.e7)/1.e7
    tau=1-R*R/2
    g=np.linspace(-1,1,501)
    t=x(g);r=np.sqrt(2-2*t)
    H=2*(2*R**3+4*r*R**2+6*r*r*R+3*r**3)/(r**3*R**5*(r+R)**2)
    w=(.005+np.exp(-.5*((t-t0)/.055)**2))*(t-tau)**2
    q=chebvander(g,D-4); b=chebvander(g,L-2)
    a=np.block([[q,-b],[-q,-b]])
    obj=np.r_[np.zeros(D-3),w@b]
    res=linprog(obj,A_ub=a,b_ub=np.r_[H,-H],bounds=(None,None),options={'threads':1})
    c=res.x
    q=C(c[:D-3]);b=C(c[D-3:])
    p=R**-3+3*R**-5*(x-tau)+(x-tau)**2*q
    e=(x-tau)**2*b
    return p.coef,e.coef
class Forces(Hinge):
    def simple(self):
        super().simple()
        Y=embedding()
        p={};errs={};diag={}
        for e in orbits:
            lo,hi=dom0(e,0);center=np.mean([Y[move(e,g)] for g in group])
            s,r=approx(lo,hi,center,self.D)
            p[e]=s
            errs[e]=many(*(scale(self.pair(e,0,z),v) for z,v in enumerate(r)))
            x=C([(lo+hi)/2,(hi-lo)/2])
            u=C.interpolate(lambda t:(1+x(t))/2/np.sqrt(2-2*x(t)),19)
            diag[e]=many(*(scale(self.pair(e,0,z),v) for z,v in enumerate(u.coef)))
        for i,j in permutations(V,2):
            if not A[i][j] or (i,j)!=min((g[i],g[j]) for g in group):continue
            R=diag[rep(edge(i,j))].copy()
            err=unit(c=1.e-8)
            for k in V:
                if k in (i,j):continue
                T,u,v=self.tripledata(i,j,k)
                a,b,c=T.norm[(0,0,0)][u],T.norm[(0,0,0)][v],T.norm[(0,0,0)][3-u-v]
                e=rep(edge(i,k))
                fs={tuple(z if h==v else 0 for h in range(3)):q for z,q in enumerate(p[e])}
                addto(R,T.eval((0,0,0),mm(fs,sub(c,mm(a,b)))))
                addto(err,errs[e])
            for s in (-1,1):
                self.block(1,('force',i,j,s));self.row(0,0,many(scale(R,s),scale(err,float(os.getenv("ERROR","1")))))
