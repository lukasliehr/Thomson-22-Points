from assess import *
def solver(K,grid=40):
 m=C.CDLL(f'./grid{K}-{grid}.so');m.mix.restype=C.c_double
 m.mix.argtypes=[C.c_void_p,C.c_void_p,C.c_int,C.c_int,C.c_int,C.c_double,C.c_int,C.c_void_p,C.c_double,C.c_double,C.c_double]
 return m
def main():
 K,g=map(int,sys.argv[1:3])
 m=solver(K,g)
 raw=mesh()
 ix=sample(400)[:int(sys.argv[3])]
 wt=float(sys.argv[4])
 t=time.time(); n=0
 for l in ix:
    x=np.zeros(2000)
    x[:1146]=np.load('runs/%05d.npy'%l)
    z=m.mix(raw[l].ctypes.data,x.ctypes.data,*map(int,sys.argv[5:8]),.24,int(sys.argv[8]),p.ctypes.data,B,wt,.002)
    n+=1
    print(l,z,time.time()-t,flush=True)
if __name__=='__main__':main()
