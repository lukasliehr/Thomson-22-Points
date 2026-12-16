"""Numerical Schur compression by local projection. Never used in acceptance."""
import numpy as np
import scipy.sparse as sp
from scipy.linalg import qr,solve_triangular
from collections import defaultdict
def transform(f):
    A=f.A;n=f.n
    counts=np.zeros(n,np.int16);slices=[]
    globalrow=np.ones(len(f.b),bool)
    for k,t,p in f.local:
        bs=f.by[k,t]
        a=bs[0]['off'];r=bs[-1];b=r['off']+r['n']*(r['n']+1)//2
        globalrow[a:b]=False
        q=np.unique(A.indices[A.indptr[a]:A.indptr[b]])
        counts[q]+=1
        slices.append((a,b,q,k,t))
    H=A[globalrow].tocsc()
    orig=np.sum(f.coreid>=0)
    core=(counts!=1)|((np.diff(H.indptr))>0)
    rows=[];cols=[];vals=[]
    for a,b,q,k,t in slices:
        c=q[(counts[q]==1)&core[q]]
        if not len(c):continue
        L=H[:,c];J=np.unique(L.indices)
        R0=L[J].toarray()
        R0/=np.maximum(np.linalg.norm(R0,axis=1),1.e-16)[:,None]
        U,R,pr=qr(R0,mode='economic',pivoting=True)
        r=sum(abs(R.diagonal())>1.e-11)
        if r==len(c):continue
        p=c[pr[:r]];d=c[pr[r:]]
        Z=solve_triangular(R[:r,:r],R[:r,r:],check_finite=False)
        assert np.max(abs(R0[:,pr[:r]]@Z-R0[:,pr[r:]]))<1.e-9
        ii,jj=np.where(abs(Z)>1.e-12)
        rows.append(p[ii]);cols.append(d[jj]);vals.append(-Z[ii,jj])
        core[d]=False
    if len(rows):
        T=sp.coo_matrix((np.concatenate(vals),(np.concatenate(rows),np.concatenate(cols))),shape=(n,n)).tocsr()
        T+=sp.eye(n,format='csr')
        f.map=T
        B=(A@T).tocsr()
        ii=np.repeat(globalrow,np.diff(B.indptr))&~core[B.indices]
        if ii.any():assert np.max(abs(B.data[ii]))<1.e-8
        B.data[ii]=0.
        B.sum_duplicates();B.eliminate_zeros();B.sort_indices()
        f.A=B;f.c=T.T@f.c
    f.core=np.flatnonzero(core)
    f.coreid[:]=-1;f.coreid[f.core]=np.arange(len(f.core))
    f.local=[(k,t,q[~core[q]]) for a,b,q,k,t in slices]
    print('shared columns',orig,'to',len(f.core),'nonzeros',A.nnz,'to',f.A.nnz,flush=True)
    return f
