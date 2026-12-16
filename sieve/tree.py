"""Small closed-interval trees for the remaining all-contact triangulations.
Numerical choices propose factor matrices and cuts only. A successful visit
always verifies the integer energy bound, or both children, including ties."""
from z22 import Q, C, ps, decode, U, Path, sys, table
import numpy as np
from table import chord
D=7; DEPTH=5; S=2**DEPTH
a,b,h,x,y=map(Q,['.475','.795','.470','.115','.435'])
domains=[(a,b),(-1,x)]+[(2*j*a*a/(1+(j-1)*b)-1,y if j==1 else h) for j in range(1,8)]
assert sys.byteorder=='little'
rank=bytes([12,5,5,3,3,4,4])
tab,rows=table(D,DEPTH,domains)
lib=C.CDLL('./lib22_7_stable.so')
lib.minimize.restype=C.c_double
lib.minimize.argtypes=[C.c_void_p,C.c_void_p,C.c_int,C.c_int,C.c_int,C.c_double,C.c_int]
lib.check_bound.restype=C.c_int64
lib.check_bound.argtypes=[C.c_int,C.c_int,C.c_int,C.c_void_p,C.c_void_p,C.c_void_p,C.c_char_p,C.c_void_p]
I,J=np.triu_indices(22,1)
grid=np.array([(chord(hi),chord(lo)+1) for lo,hi in domains],float)/10**9
def search(line,budget):
    graph=decode(line)
    tags=bytes(0 if j in graph[i] else 1+len(graph[i]&graph[j]) for i,j in ps)
    base=grid[list(tags)]
    nodes=0
    def visit(cuts,start):
        nonlocal nodes
        if nodes>=budget:return False
        nodes+=1
        g=np.ascontiguousarray(1-.5*(base[:,:1]+(base[:,1:]-base[:,:1])*cuts[:,::-1]/S)**2)
        F=np.zeros((36,22)) if start is None else start.copy()
        arg=(190,290,540,.115,41) if start is None else (15,70,115,.115,0)
        flt=lib.minimize(g.ctypes.data,F.ctypes.data,*arg)
        packed=np.rint(F*32768).clip(-32767,32767).astype('<i2').tobytes()
        bound=lib.check_bound(D,rows,len(domains),tab,tags,rank,packed,cuts.ctypes.data)
        if Q(bound,1<<42)>U:return True
        if nodes+2>budget:return False
        co=np.add.reduceat(F[:,I]*F[:,J],np.cumsum([0]+list(rank))[:-1],axis=0).T
        T=np.linspace(*g.T,48).T
        f=(2-2*T)**(-.5)-2*(np.polynomial.legendre.legvander(T,D)[:,:,1:]*co[:,None,:]).sum(2)
        prob=np.exp(-np.maximum(0,(f-f.min(axis=1)[:,None])-.000008)/.000025)
        prob/=prob.sum(axis=1)[:,None]
        s=prob.cumsum(1);m=(T*prob).sum(1)
        v=((m[:,None]-T)*prob).cumsum(1)
        score=(v*v/np.maximum(.05,s*(1-s)))*np.maximum(.25,1+m[:,None])**1.25
        score[cuts[:,1]-cuts[:,0]<2]=0
        score[:, -1]=0
        e,j=np.unravel_index(score.argmax(),score.shape)
        if score[e,j]<1.e-10:return False
        p=s[e,j]
        w=m[e]+.5*v[e,j]*(1/max(1e-8,1-p)-1/max(1e-8,p))
        lo,hi=base[e]
        k=round(S*((2-2*w)**.5-lo)/(hi-lo))
        k=max(int(cuts[e,0])+1,min(int(cuts[e,1])-1,k))
        assert cuts[e,0]<k<cuts[e,1]
        left=cuts.copy();right=cuts.copy()
        left[e,1]=k;right[e,0]=k
        return visit(left,F) and visit(right,F)
    result=visit(np.tile(np.array([0,S],dtype=np.uint8),(231,1)),None)
    return result,nodes
def run():
    src,dst,budget=sys.argv[1:4];counts={}; leftover=[]
    for line in Path(src).read_text().splitlines():
        passed,nodes=search(line,int(budget))
        if not passed:leftover.append(line+'\n')
        else:counts[nodes]=counts.get(nodes,0)+1
    Path(dst).write_text(''.join(leftover))
    print('proved',sum(counts.values()),'remaining',len(leftover),'verified leaves',sum((n+1)//2*v for n,v in counts.items()),'nodes',counts)
if __name__=='__main__':run()
