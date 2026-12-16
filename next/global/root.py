from dapi import *
import struct,itertools
def initrow(i):
    y=base(i);assert len(y)==1146
    x=np.zeros(1147)
    x[:1143]=y[:1143];x[1144:]=y[1143:]
    x[1143]=.02
    return x
def solvetop():
    src=mesh();sol,check=kernel();t=time.time()
    ids=list(map(int,Path('indices.txt').read_text().split()))
    start,nt,wt,seed,a,b,c=map(int,sys.argv[1:8])
    if len(sys.argv)>8:
        ids=[10157,11323]+list(np.random.default_rng(625).permutation(ids)[:int(sys.argv[8])])
    with open(f'runs/{wt}d{seed}-{start}.bin','wb') as f:
        for i in ids[start::nt]:
            row=src[i]
            x=initrow(i)
            z=sol(row,x,wt,0,0,(a,b,c),seed)
            score=check(row,x,wt,0,0)
            print(i, 'Y' if score>int(U*(1<<42)) else 'N',score,round(z,6), *np.round(x[-4:],6),round(time.time()-t,2),flush=True)
            f.write(x.tobytes())
if __name__=='__main__':solvetop()
