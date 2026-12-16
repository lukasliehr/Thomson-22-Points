"""Compress rooted PSD constraints then eliminate their coupling by Woodbury.
This code only proposes factors. The exact test always uses full-size blocks.
"""
from pathlib import Path
import sys,os,time
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'hybrid'))
import numpy as np, scipy.sparse as sp, scipy.linalg as la
from types import SimpleNamespace
from collections import defaultdict
import core
from core import svec,bt,mat
from cases import Hybrid
from state import A,group,V,vertices,ROW,neigh,edge,PROFILE,eligible
from functools import lru_cache

def feats(i,k,d):
    F=[(None,0)] if k==0 else []
    F.extend((j,p) for j in V if i!=j for p in range(int(k==0),d-k+1)
             if eligible(PROFILE,i,j,k,p,A,neigh))
    return F
def classes(i,k,d):
    F=feats(i,k,d)
    f=lambda j,p:(2 if j==None else int(A[i][j]),p)
    if os.getenv('GROUP')=='cn':
        f=lambda j,p:((5 if j==None else 4 if A[i][j] else min(2,len(neigh[edge(i,j)]))),p)
    U=sorted({f(j,p) for j,p in F})
    R=np.array([[float(f(j,p)==t) for j,p in F] for t in U])
    return R/np.sqrt((R**2).sum(1))[:,None]
def pos(n):return n*(n+1)//2
def act(Q):
    # The matrix of X -> Q X Q^T in svec coordinates
    k,n=Q.shape
    i,j,d=core.tri(n);a,b,c=core.tri(k)
    return (Q[a[:,None],i]*Q[b[:,None],j]+Q[a[:,None],j]*Q[b[:,None],i])*(.5*c[:,None]*d)

class Small:
    def __init__(self,B,f,proj):
        self.f=f;self.p=proj
        self.tags={}
        self.blocks=[]
        self.by=defaultdict(list)
        self.n=f.n;self.c=f.c;self.f0=f.f0;self.nu=0
        self.groups=defaultdict(list);self.extra=[];self.loc={}
        self.hard=[]
        rows=[];cols=[];vals=[]
        sel=[];offset=0
        for n,start,tag,loc in B.blocks:
            if tag[0]=='root':
                Q=proj[tag]
                assert Q.shape[1]==n,(Q.shape,n,tag)
                k=Q.shape[0]
                if not k:continue
                Vv=sp.coo_matrix(act(Q))
                rows.extend(Vv.row+offset);cols.extend(Vv.col+start);vals.extend(Vv.data)
            else:
                k=n
                rows.extend(range(offset,offset+pos(n)));cols.extend(range(start,start+pos(n)));vals.extend([1.]*pos(n))
            self.blocks.append((k,offset,tag,loc))
            self.groups[k].append(offset)
            self.nu+=k
            if tag[0] in ('angle','slope','root'):
                self.extra.extend(range(offset,offset+pos(k)))
                self.hard.append((k,offset))
            elif loc is None:sel.extend(range(offset,offset+pos(k)))
            else:
                self.by[loc].append(dict(n=k,off=offset))
                self.loc[loc]=(self.loc.get(loc,(offset,0))[0],offset+pos(k))
            offset+=pos(k)
        self.extra=np.array(self.extra,dtype=int)
        self.transform=sp.coo_matrix((vals,(rows,cols)),shape=(offset,len(f.b))).tocsr()
        self.A=(self.transform@f.A).tocsr()
        self.A.sum_duplicates();self.A.eliminate_zeros();self.A.sort_indices()
        self.b=self.transform@f.b
        self.core=np.unique(self.A[sel].indices)
        self.coreid=np.full(self.n,-1,dtype=int);self.coreid[self.core]=np.arange(len(self.core))
        for k,r in self.groups.items():
            self.groups[k]=np.array(r)[:,None]+np.arange(pos(k))
        self.local=[]
        for loc,(a,z) in self.loc.items():
            r=np.setdiff1d(np.unique(self.A[a:z].indices),self.core)
            self.local.append((*loc,r))
    def expand(self,z):return self.transform.T@z

class Bordered(core.NT):
    def __init__(self,f,init=.25):
        self.E=f.A[f.extra].tocsr()
        self.P=self.E[:,f.core].toarray()
        A=f.A
        f.A=A.copy()
        for i in f.extra:f.A.data[f.A.indptr[i]:f.A.indptr[i+1]]=0
        f.A.eliminate_zeros()
        super().__init__(f,init)
        f.A=A
        self.seq=[]
        for ci,pr,_ in self.local:
            if not pr.shape[1]:continue
            K=self.E[:,pr.ravel()].T.tocsr()
            ii,jj=K.nonzero()
            gr=ii//pr.shape[1]
            coords,idx=np.unique(gr*len(f.extra)+jj,return_inverse=True)
            labs=coords//len(f.extra)
            counts=np.bincount(labs,minlength=len(pr))
            mx=max(counts)
            col=np.zeros((len(pr),mx),np.int32)
            ix=np.arange(len(labs))-(np.cumsum(counts)-counts)[labs]
            col[labs,ix]=coords%len(f.extra)
            arr=np.zeros((len(pr),mx,pr.shape[1]))
            arr[gr,ix[idx],ii%pr.shape[1]]=K.data
            self.seq.append((col,arr))
        imap={int(h):i for i,h in enumerate(f.extra)}
        self.mb=defaultdict(list)
        for k,t in f.hard:self.mb[k].append((np.searchsorted(f.groups[k][:,0],t),imap[t]))
        self.parts=[]
        for k,r in self.mb.items():
            i,j=np.array(r).T
            self.parts.append((k,i,j[:,None]+np.arange(pos(k))))
    def hess(self):
        G=super().hess()
        t=time.time()
        B=self.P.copy()
        q=B.shape[0];W=np.zeros((q,q))
        for n,ids,ix in self.parts:
            i,j,d=core.tri(n)
            T=np.linalg.inv(self.info[n][-1][ids])
            W[ix[:,:,None],ix[:,None,:]]=(T[:,i[:,None],i]*T[:,j[:,None],j]+T[:,i[:,None],j]*T[:,j[:,None],i])*(.5*d[:,None]*d)
        self.back=[]
        for (c,p,R,Z),(col,V) in zip(self.ops,self.seq,strict=True):
            Y=V@R
            np.add.at(B,(col[:,:,None],c[:,None,:]),-(V@Z))
            np.add.at(W,(col[:,:,None],col[:,None,:]),Y@bt(V))
            self.back.append((col,Y))
        self.B=B;self.W=W
        self.tm['border']+=time.time()-t
        return G
    def factor(self,G):
        super().factor(G)
        # G=diag(1/gre) U^T U diag(1/gre)
        X=la.solve_triangular(self.fact,self.gre[:,None]*self.B.T,trans='T',lower=False,check_finite=False)
        self.W+=X.T@X
        self.Y=la.solve_triangular(self.fact,X,lower=False,check_finite=False)*self.gre[:,None]
        self.qscale=1/np.sqrt(np.maximum(self.W.diagonal(),1e-25))
        self.W*=self.qscale[None,:]
        self.W*=self.qscale[:,None]
        self.W,err=core.dpotrf(self.W.T,lower=0,overwrite_a=1,clean=0)
        if err:raise ValueError(('border',err))
    def solve(self,rhs):
        y=super().solve(rhs)
        z=self.E@y
        z,err=core.dpotrs(self.W,z*self.qscale,lower=0)
        assert err==0
        z*=self.qscale
        q=self.Y@z
        y[self.f.core]-=q
        for (c,p,R,Z),(col,Y) in zip(self.ops,self.back,strict=True):
            y[p]+=(Z@q[c][:,:,None]-bt(Y)@z[col][:,:,None])[:,:,0]
        return y

def basic(D):
    B=Hybrid(D,10);B.build()
    f=B.numerical();B.entry=[]
    P={tag:classes(tag[1],tag[2],D//2) for _,_,tag,_ in B.blocks if tag[0]=='root'}
    return B,f,P
if __name__=='__main__':
    d=int(os.environ.get('D','4'));t=time.time()
    B,f,P=basic(d)
    m=Small(B,f,P)
    print(ROW,'original',f.n,len(f.core),'reduced',len(m.core),len(m.extra),'build',time.time()-t,flush=True)
    h=Bordered(m)
    print('test',h.test(),time.time()-t,flush=True)
    for i in range(60):
        try:h.iter()
        except (ValueError,np.linalg.LinAlgError) as e:
            print(e);break
        pp,dd,gap,r1,r2=h.cost()
        print(i,pp,dd,gap,r1,r2,'time',round(time.time()-t,3),'cpu',round(time.process_time(),2),flush=True)
        if gap<1.e-10 and r1<1.e-6:break
        if dd>185.288 and r1<1.e-5 and r2<2.e-5:break
    print(dict(h.tm),flush=True)
    np.savez(os.getenv('TAG','small')+'.npz',x=h.x,z=m.expand(h.z))
