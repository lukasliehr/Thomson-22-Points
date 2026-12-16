"""Conservative dense Schur dimension for an asymmetric triangulation."""
from mesh import *
from collections import Counter
import statistics
def exposure(d,c,p):
    if p=='spokes':return d if c==3 else 0
    if p=='wedge':return d if c>=2 else 0
    if p=='near':return d if c>=1 else 0
    if p=='thin':return d if c==3 else 1
    if p=='blend':return d if c>=2 else 1
    if p=='trim':return d if c>=2 else 2
    if p=='low':return d if c==3 else 2
    assert p=='full'
    return d

@lru_cache(None)
def triple_count(d,p,caps,k):
    cut=[exposure(d,c,p) for c in caps]
    S=set()
    for i in range(3):
        j,l=(i+1)%3,(i+2)%3
        if not k[i]:continue
        X,Y=cut[j],cut[l]
        if min(X,Y)<=0:continue
        for z in range(min(X,Y)+1):
            for x in range(X-z+1):
                for y in range(Y-z+1):
                    if (z>0)+(x>0)+(y>0)<2:continue
                    a=[0]*3
                    a[i],a[j],a[l]=z,x,y
                    S.add(tuple(a))
    return len(S)

def size(row,nn=22):
    A,G=setup(row)
    if len(G)>1:return None
    d=list(map(sum,A))
    C={(i,j):(3 if A[i][j] else min(2,sum(a&b for a,b in zip(A[i],A[j])))) for i,j in pairs}
    active=sum(A[i][j] and min(d[i],d[j])>4 for i,j in pairs)
    # Opposite vertex indexing. Prefer roots at degree defects.
    chosen=set(sorted(V,key=lambda i:(-abs(2*d[i]-11),i))[:nn])
    keys=Counter(((C[j,k],C[i,k],C[i,j]),(i in chosen,j in chosen,k in chosen)) for i,j,k in itertools.combinations(V,3))
    def count(k,p):
        return 2310+19*active+sum(m*triple_count(k//2,p,*key) for key,m in keys.items())
    return {(k,p):count(k,p) for k in (4,6,8) for p in ('full','trim','near','blend','low','wedge','thin','spokes')}

if __name__=="__main__":
    import sys
    nn=int(sys.argv[1]) if len(sys.argv)>1 else 22
    ids=list(map(int,(HERE.parent/'cells/weak.txt').read_text().split()))[:int(sys.argv[2]) if len(sys.argv)>2 else 178]
    sizes=[v for i in ids if (v:=size(i,nn))]
    print('asymmetric',len(sizes),'chosen roots',nn)
    for k in sizes[0]:
        vals=[x[k] for x in sizes]
        print(k,min(vals),round(statistics.median(vals)),max(vals))
