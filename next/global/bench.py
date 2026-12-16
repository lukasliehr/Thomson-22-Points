from pathlib import Path
import numpy as np,ctypes as C,time,sys
D=Path('../../families')
def mesh(g6=D/'weak-open.g6'):
    bits=np.frombuffer(Path(g6).read_bytes(),'u1').reshape(-1,41)
    b=np.unpackbits((bits[:,1:-1]-63)[:,:,None],axis=2)[:,:,2:].reshape(len(bits),-1)
    G=np.zeros((len(bits),22,22),'u1')
    G[:,*np.tril_indices(22,-1)]=b[:,:231]
    return np.ascontiguousarray((G+G.transpose(0,2,1))[:,*np.triu_indices(22,1)])
def sample(n,seed=182):
    return [10157,11323]+list(np.random.default_rng(seed).choice(16060,n,replace=False))
def solve():
    m=C.CDLL(str(D/'mix.so'));m.mix.restype=C.c_double
    m.mix.argtypes=[C.c_void_p,C.c_void_p,C.c_int,C.c_int,C.c_int,C.c_double,C.c_int]
    return m
def main():
    m=solve()
    raw=mesh()
    index=sample(400)
    i,k=map(int,sys.argv[1:3])
    t=time.time(); n=0
    for l in index[i::k]:
        x=np.zeros(1146)
        z=m.mix(raw[l].ctypes.data,x.ctypes.data,310,900,1100,.24,44)
        n+=1
        print(l,z,x[-3],x[-2],x[-1],time.time()-t,flush=True)
        np.save('runs/%05d'%l,x)
if __name__=='__main__':main()
