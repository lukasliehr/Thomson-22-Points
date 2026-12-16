"""Numerical compression. Only verify.py checks a proposed witness."""
import os,sys,json,lzma
from pathlib import Path
src,case,deg,bits,drop,out=sys.argv[1:]
os.environ.update(ROW=case,DF='4',STYLE='0')
from cases import Hybrid
from core import mat
import numpy as np
B=Hybrid(int(deg),10)
B.build()
Z=np.load(src+'.pol.npy')
assert len(Z)==len(B.entry)
bits=int(bits);drop=float(drop)
factors=[]
from state import vertices,V,rep,exps,move
from cases import dom0
from angles import fit
prices={i:0 for i in vertices}

for n,i,tag,k in B.blocks:
    z=mat(Z[i:i+n*(n+1)//2],n)
    if tag[0]=="angle":
        prices[tag[1]]+=tag[2]*z[0,0]
        continue
    w,v=np.linalg.eigh(z)
    keep=w>drop
    y=v[:,keep]*np.sqrt(w[keep])
    y=np.linalg.qr(y.T,mode='r').T
    if y.size:
        U=np.rint(y*2**bits)
        assert np.max(abs(U),initial=0)<2**62
        factors.append(U.astype(np.int64).tolist())
    else:factors.append([])
ang=None
if os.getenv("ANGLE","0")=="1":
    from numpy.polynomial.chebyshev import chebval3d
    prices={str(i):int(np.rint(v*2**42/sum(rep((j,))[0]==i for j in V))) for i,v in prices.items()}
    anglepolys={};costs={};loss=0
    D=int(deg)
    for t,T in B.tri.items():
        if not T.face:continue
        box=[dom0(e,0) for e in T.E]
        Z={};w=[0]*3
        for i in range(3):
            v0=rep((t[i],))[0]
            aa,bb,cc=[j for j in range(3) if j!=2-i]+[2-i]
            wt=prices[str(v0)]/2**42;w[cc]=wt
            for e,v in fit(D,tuple(box[j] for j in (aa,bb,cc))).items():
                exp=[0]*3;exp[aa],exp[bb],exp[cc]=e
                r=tuple(exp)
                Z[r]=Z.get(r,0)+v*wt
        anglepolys[str(t)]=[int(np.rint(Z[e]*2**42)) for e in exps(D)]
        coords=np.meshgrid(*([np.linspace(-1,1,23)]*3),indexing="ij")
        U=[(l+h)/2+(h-l)/2*x for (l,h),x in zip(box,coords)]
        a,b,c=U
        det=1+2*a*b*c-a*a-b*b-c*c
        h2=.817**2
        H=det-h2*(3-a*a-b*b-c*c+2*(a*b+a*c+b*c-a-b-c))
        mask=(H>=0)&(sum(y<.475 for y in U)<=1)&((sum(y<.475 for y in U)==0)|(sum(y<.515 for y in U)<=1))
        theta=sum(w[i]*np.arctan2(np.sqrt(det),U[i]-U[i-1]*U[i-2]) for i in range(3))
        mat=np.zeros((D+1,)*3)
        for e,v in Z.items(): mat[e]=v
        corr=theta-chebval3d(*coords,mat)
        q=max(5e-7,float(np.max(corr[mask])))
        costs[str(t)]=int(np.ceil((float(os.getenv("SAFETY","1.45"))*q+1e-6)*1e9))
        from state import group
        loss+=len({move(t,p) for p in group})*costs[str(t)]*1e-9
        print("price loss",t,q,costs[str(t)])
    print("loss forecast",loss)
    ang=(prices,anglepolys,costs)
with lzma.open(out,'wt',preset=5) as f:
    json.dump(dict(row=int(case),profile=os.getenv("PROFILE","full"),D=int(deg),bits=bits,factors=factors,angles=ang),f,separators=(',',':'))
print(Path(out).stat().st_size,"bytes")
