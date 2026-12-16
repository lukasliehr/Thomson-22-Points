from pilot import *
def solver():
 m=C.CDLL('./mix.so')
 m.mix.restype=C.c_double
 m.mix.argtypes=[C.c_void_p,C.c_void_p,C.c_int,C.c_int,C.c_int,C.c_double,C.c_int]
 return m
def run(size,p,maxit):
 m=solver()
 raw=sample(size)
 scores=[]
 for G in raw:
    M=np.ascontiguousarray(G[np.triu_indices(22,1)],'u1')
    F=np.zeros(36*22+354)
    scores.append(m.mix(M.ctypes.data,F.ctypes.data,maxit//3,maxit//3,maxit//3,p,44))
 print('Grid-only proposal statistics, no checked exclusions', size,p,maxit, np.percentile(scores,[0,10,25,50,75,90,100]),sum(x>.003 for x in scores),flush=True)
if __name__=='__main__':run(int(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]))
