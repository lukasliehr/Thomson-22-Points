"""Refine rooted rows by negative eigenvectors, expand the dyadic proposal for checking."""
from small import *
def run(B,f,P,steps=6,inc=2,target=185.28753615):
    start=time.time()
    prefix=os.getenv('TAG','approx')
    for loop in range(steps):
        m=Small(B,f,P)
        h=Bordered(m)
        print('pass',loop,len(m.core),len(m.extra),'build',round(time.time()-start,1),flush=True)
        assert h.test()<2e-6
        score=-1.e14;low=-1.e14
        for i in range(65):
            try:h.iter()
            except (ValueError,np.linalg.LinAlgError) as e:
                print(e);break
            pp,dd,gap,r1,r2=h.cost()
            fit=dd-10*r2
            if np.isfinite(fit) and fit>score and r2<.001:
                score=fit;low=dd;X=h.x.copy();Z=h.z.copy();up=pp
            if i%10==0 or fit>=target:print('step',i,pp,dd,gap,r1,r2,'cpu',round(time.process_time(),2),flush=True)
            if score>target+.00008 and r1<1.e-6 and r2<.00001:break
            if gap<5e-10 or (r1<1.e-8 and gap<5e-9 and pp<target-.001):break
            if i>25 and r2>.02 and low>0:break
        if low<0:raise ValueError("unusable iterate")
        print('best',low,up,'cpu',time.process_time(),flush=True)
        z=m.expand(Z)
        approx=f.f0-z@f.b-np.sum(abs(f.c-f.A.T@z))
        print('residual estimate',approx,flush=True)
        if low>target:
            np.save(prefix+'.pol.npy',z)
            if approx>target+1.e-5:break
        if loop+1>=steps:break
        slack=f.b+f.A@X
        errors=[]
        for n,start0,tag,_ in B.blocks:
            if tag[0]!='root':continue
            R=mat(slack[start0:start0+pos(n)],n)
            w,V=np.linalg.eigh(R)
            errors.append(w[0])
            cnt=min(inc,int(np.sum(w<-.00001)))
            F=P[tag]
            if cnt==0:continue
            W=np.vstack([F,V[:,:cnt].T])
            P[tag]=np.linalg.qr(W.T,mode='reduced')[0].T
        print('violations',min(errors),max(errors),sum(errors),flush=True)
        del m,h
if __name__=='__main__':
    D=int(os.getenv("D",6))
    B,f,P=basic(D)
    run(B,f,P,int(os.getenv("LIMIT",5)),int(os.getenv("ADD",2)))
