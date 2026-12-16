import numpy as np,ctypes as C,sys,json
from z22 import Q,ps
G=json.load(open('../candidate/graph.json'))
m=C.CDLL('./lib22_7_stable.so')
m.minimize.restype=C.c_double
m.minimize.argtypes=[C.c_void_p,C.c_void_p,C.c_int,C.c_int,C.c_int,C.c_double,C.c_int]
a,b,h,x,y=[Q(p,1000) for p in map(int,sys.argv[1:])]
A=np.array(G['adjacency'])
common=A@A
B=np.array([(a,b) if A[i,j] else (2*int(common[i,j])*a*a/(1+(int(common[i,j])-1)*b)-1 if common[i,j] else -1,[x,y,h][min(common[i,j],2)]) for i,j in ps],float)
print('threshold',a,b,h,x,y)
for row in G['pair_orbits']:
 j=ps.index(tuple(row['pair']));t=float(row['t'])
 for s,val in ([(0,.50),(1,.79)] if t>.5 else [(1,.43)]):
    if (s==0 and B[j,0]>=val) or (s==1 and B[j,1]<=val):continue
    M=B.copy();M[j,1-s]=val
    F=np.zeros((36,22))
    valm=m.minimize(M.ctypes.data,F.ctypes.data,160,260,440,.12,44)
    print(row['pair'],round(t,4),val,round(valm,7),flush=True)
