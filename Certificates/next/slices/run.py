import os,sys
from pathlib import Path
sys.path.insert(0,str(Path('../cells').resolve()))
from cuts import *
import struct,itertools,os
from collections import Counter
lim=int(U*(1<<42))
def cert(x,wt):
    F,q=pack(x)
    if abs(q).max()>=2**31:return bytes([252,wt])+F.tobytes()+q.astype("<i8").tobytes()
    return bytes([255,wt])+F.tobytes()+q.astype('<i4').tobytes()
def start(i):
    x=np.zeros(1888)
    x[:1146]=np.fromfile(f'../global/runs/3-part{i%12:02}.bin','d',count=1146,offset=8*1146*(i//12))
    return x
def solve(row,V,call,masks,init,budget,wt,mode,strong=False):
    memo=[];cnt=0;h=0;leaves=0;best=-2;low=1<<62
    def visit(Y,N,q,x,lev):
        nonlocal cnt,h,leaves,best,low
        if cnt>=budget:return
        cnt+=1;h=max(h,lev)
        if not strong:
            used_high=sum(1<<int(i) for i in np.flatnonzero(q[row>0,0]))
            if Y&used_high:return bytes([254])
            possible,used,free=masks(row,Y,N|used_high)
            if not possible:
                leaves+=1
                return bytes([254])
        else:used=free=0
        # Only the integer verifier can accept a leaf.
        x=x.copy()
        loops=[(0,75,125),(40,145,320)] if lev else [(200,640,1230),(400,1060,1790)]
        for trial,(a,b,c) in enumerate(loops):
            z,s,t=call(row,x,wt,Y,N,q,strong,b,c,a,-1,stop=.012)
            if not np.all(np.isfinite(x)) or np.max(np.abs(x))>=4:return
            if z>=-.00005 or trial or not lev:
                bound=V.test(row,x,wt,Y,N,q,strong)
                if bound>lim:
                    low=min(low,bound)
                    leaves+=1
                    return cert(x,wt)
            if z<-.006:break
        best=z
        if lev>=90:return
        sep=t[:,2]-t[:,1]**2
        sep[row==0]*=.002
        sep[q[:,1]-q[:,0]<=1]=0
        for e in np.flatnonzero(row):
            l=int(q[e,0]);r=min(8,int(q[e,1]))
            if r-l<=1 or r<=2:sep[e]=0
        cand=[]
        if free and not strong and mode:
            fav=[(min(s[i],1-s[i]),i) for i in range(60) if free>>i&1]
            for z0,e in sorted(fav,reverse=True)[:4]:
                cand.append(((.0001+max(z0,0.))*mode,True,e,0))
        for e in np.argsort(-sep)[:5]:
            if sep[e]<=1e-8: break
            if row[e]:c=max(2,int(q[e,0])+1,min(int(q[e,1])-1,7,round((t[e,1]-.475)/.04)))
            else:c=max(int(q[e,0])+1,min(int(q[e,1])-1,round(64*(t[e,1]+1))))
            cand.append((sep[e],False,int(e),c))
        if not cand:return
        _,flag,e,c=max(cand)
        if len(memo)<100:memo.append((lev,Y,N,int(free.bit_count()),float(round(z,5)),int(flag),e,c,round(float(s[e] if flag else sep[e]),4)))
        if flag:
            b=1<<e
            # Harder child first
            r=visit(Y,N|b,q,x,lev+1)
            if not r:return
            l=visit(Y|b,N,q,x,lev+1)
            if not l:return
            return bytes([e])+l+r
        else:
            assert q[e,0]<c<q[e,1]
            a=q.copy();b=q.copy();a[e,1]=b[e,0]=c
            l=visit(Y,N,a,x,lev+1)
            if not l:return
            r=visit(Y,N,b,x,lev+1)
            if not r:return
            return bytes([253,e,c])+l+r
    w=visit(0,0,cuts0(),init,0)
    return w,(cnt,h,leaves,round(best,5),low),memo

def extend():
    folder,budget,mode,a,n,limit=sys.argv[1:7];folder=Path(folder);folder.mkdir(exist_ok=True)
    src=mesh();sol=opt();V=Exact();S=masks();u=inputs();t=time.time()
    ids=list(map(int,Path('../cells/weak.txt').read_text().split()))
    ids=np.random.default_rng(625).permutation(ids)[:int(limit)]
    for i in ids[int(a)::int(n)]:
        row=src[i];wt=0;tic=time.process_time()
        x=u[i].copy()
        w,log,memo=solve(row,V,sol,S,x,int(budget),wt,float(mode))
        if w:(folder/f'{i}.bin').write_bytes(w)
        (folder/f'{i}.log').write_text(repr(memo))
        print(i,'Y' if w else 'N',*log,round(time.process_time()-tic,2),round(time.time()-t,2),flush=True)
if __name__=='__main__':extend()
