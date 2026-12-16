"""Empty cap, numerical search. One of N=23 sites is an uncharged auxiliary pole."""
from search import Strong,np,sys,time,os,dense
import refine
def main():
 h,D,G,steps=float(sys.argv[1]),*map(int,sys.argv[2:5])
 tag=sys.argv[5]
 args=[23,0,h,.795,D,G,8,15,16,0,3,0]
 m=Strong(*args)
 S=[m.initial(p,1000 if p==2 else 1450) for p in (2,3)]
 rng=np.random.default_rng(42);best=0
 for i in range(steps):
    st=time.time()
    mats=[m.data(j+2,a) for j,a in enumerate(S)]
    A=np.vstack([M[0] for M in mats]); b=np.hstack([M[1] for M in mats])
    scale=sum(m.w)
    A[:,1]=A[:,2]-A[:,3]*(m.w[2]/m.w[3])
    A[:,0]=1.;A[:,2:4]=0
    reg=1.e-5
    A+=reg/scale*m.diag[None,:]
    aux=np.eye(m.n)[4:m.L,:]*.001
    A=np.vstack([A,aux,-aux])
    bb=np.r_[b,np.ones(2*len(aux))*.001]
    x,z,it,gap,err,bd=dense.solve(-A,bb,m.nk,m.Z-m.typed,tol=4e-10,verbose=False)
    dual=np.split(scale*z[:len(b)],[len(S[0])])
    x[:4]=x[0]+np.r_[0.,0.,x[1],-x[1]*m.w[2]/m.w[3]]+reg/scale*(m.diag@x)
    ret=[refine.screen(m,j+2,x,a,rng,i,i==steps-1) for j,a in enumerate(S)]
    loss=np.array([0.,0.]+[v[0] for v in ret])*m.w
    bound=m.w@x[:4]+sum(loss)
    print(i,round(time.time()-st,2),'raw',round(m.w@x[:4],8),'corrected',round(bound,8),'loss',loss[2:],'gap',gap,'error',err,flush=True)
    if bound>best:
       best=bound; np.savez(tag+'.npz',x=x,args=np.array(args),loss=loss)
    T=[]
    for p,a in enumerate(S):
        keep=np.ones(len(a),bool)
        if i%5==4 or len(a)>3200:
            keep=dual[p]>.00002; keep[:200]=True
            keep[np.argsort(-dual[p])[:[650,900][p]]]=True
        T.append(np.vstack([a[keep],ret[p][1]]))
    S=T
    if bound>185.296 or i>=10 and m.w@x[:4]<185.2874:break
if __name__=="__main__":main()
