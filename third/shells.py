"""Refine each mesh edge into weak or strong with 0/1/2 weak rims."""
from functools import lru_cache

def resolution(C,Q,rep,group,move,allowed,faces,total,boxes,new,level):
    a=Q(475,1000);b=Q(795,1000);l=Q(334978,1000000)
    r=Q(515,1000);s=Q(626,1000)
    def weighted(items):
        R={}
        for t,V in items:
            for i,v in V.items():R[i]=R.get(i,0)+t*v
        return {i:v for i,v in R.items() if v}
    def add(*vs):return weighted((1,v) for v in vs)
    @lru_cache(None)
    def change(src,dst):
        # T_j((2t-A-B)/(B-A)) in the source coordinate.
        x,y=src;u,v=dst
        f=(x+y-u-v)/(v-u);g=(y-x)/(v-u)
        P=[{0:Q(1)},{0:f,1:g}]
        for j in range(2,20):
            q={}
            for k,t in P[-1].items():
                for h,z in ((k,2*f*t),(abs(k-1),t*g),(k+1,t*g)):q[h]=q.get(h,0)+z
            for k,t in P[-2].items():q[k]=q.get(k,0)-t
            P.append({i:z for i,z in q.items() if z})
        return P
    def shift(M,src,dst):
        return [weighted((z,M[j]) for j,z in p.items()) for p in change(src,dst)[:len(M)]]
    size=lambda t:len({move(t,p) for p in group})
    Z={e:[{} for _ in range(5)] for e in C}
    for t,E,parts in faces:
        for i,Ei in enumerate(E):
            e=rep(Ei);w=Q(size(t),size(e))
            for j,J in parts.items():
                if i==j:continue
                for d in range(5):
                    rj=J[tuple(d if k==i else 0 for k in range(3))]
                    Z[e][d]=weighted(((1,Z[e][d]),(w,rj)))
    result={};extended={}
    for e in sorted(C):
        full=boxes[e]
        W=shift(allowed[e],(l,a),full) if e in allowed else [{}]*5
        R=Z[e]
        M=total[e]
        # All variables through degree four use the common edge coordinate.
        split=[]
        if e in allowed:split.append(((l,a),allowed[e]))
        if level==2:
            double=[new() for q in range(5)]
            D=shift(double,(s,b),full)
            first=[weighted(((1,x),(-2,y))) for x,y in zip(R,D)]
            zero=[weighted(((1,x),(-1,y),(-1,z),(1,v))) for x,y,z,v in zip(M,W,R,D)]
            split.extend([((s,b),double),((r,b),shift(first,full,(r,b))),((a,b),shift(zero,full,(a,b)))])
        else:
            zero=[weighted(((1,x),(-1,y))) for x,y in zip(M,W)]
            split.append(((a,b),shift(zero,full,(a,b))))
        high=[]
        for j,(box,X) in enumerate(split):
            aux=X+[new() for _ in range(15)] if j!=len(split)-1 else X+M[5:]
            high.append((box,aux))
        extended[e]=high
        U=[shift(X,box,full) for box,X in high]
        result[e]=M[:5]+[add(*row) for row in list(zip(*U))[5:]]
    return extended,result
