"""Directed stationarity corrections for the labelled comparison."""
from math import comb
from itertools import permutations
from functools import lru_cache

def edge(i,j):
    return min(i,j),max(i,j)

def orbits(graph,group):
    seen=set()
    for i,j in permutations(range(22),2):
        if (i,j) in seen or not (graph[i]>>j&1):continue
        row=sorted({(p[i],p[j]) for p in group})
        seen.update(row)
        yield row

def prepare(ar,table,graph,group,ct):
    Q=ar.Q
    linear=ar.linear
    add,mul,sub=ar.uadd,ar.umul,lambda a,b:ar.uadd(a,b,-1)
    def smul(p,s):
        return [s*q for q in p]

    def nonnegative(p,lo,hi):
        # Exact univariate Bernstein comparison on a rational chord interval.
        a=ar.ucompose(p,[lo,hi-lo])
        n=len(a)-1
        b=[sum((Q(comb(k,j),comb(n,j))*a[j] for j in range(k+1)),Q(0)) for k in range(n+1)]
        def visit(b,d):
            if min(b)>=0:return
            assert d<30 and b[0]>=0 and b[-1]>=0
            x,y=[],[]
            while b:
                x.append(b[0]);y.append(b[-1])
                b=[(u+v)/2 for u,v in zip(b,b[1:])]
            visit(x,d+1); visit(y[::-1],d+1)
        visit(b,0)

    @lru_cache(None)
    def bound(lo,hi,s0,s1,center,series,errors):
        assert center>0 and len(series)<=10 and len(errors)<=24
        assert all(type(v)==int for v in (center,*series,*errors))
        R=Q(center,10**7)
        tau=1-R*R/2
        q=ar.ucheb_to_mono([Q(v,10**11) for v in series])
        b=ar.ucheb_to_mono([Q(v,10**10) for v in errors])
        # h(r)=(f'(1-r²/2)-R^-3-3R^-5(t-tau))/(t-tau)^2.
        num=[4*R**3,8*R**2,12*R,Q(6)]
        den=[Q(0)]*3+[R**7,2*R**6,R**5]
        x=[(2-hi-lo)/(hi-lo),Q(0),-1/(hi-lo)]
        # For both signs, b + sign*(h - q) >= 0.
        for sign in (-1,1):
            poly=mul(den,ar.ucompose(add(b,q,-sign),x))
            nonnegative(add(poly,num,sign),s0,s1)
        w=[(lo+hi)/2-tau,(hi-lo)/2]
        p=add(add([R**-3],smul(w,3*R**-5)),mul(mul(w,w),q))
        e=mul(mul(w,w),b)
        return p,e

    P={}
    for i,j in ct.edges:
        rec=ct.pair[i,j]
        item=table[f'{i},{j}']
        P[i,j]=bound(rec['lo'],rec['hi'],rec['s0'],rec['s1'],item['R'],tuple(item['q']),tuple(item['b']))

    # Extract the two nonnegative coefficients for each directed contact.
    coeff={};masses={}
    for k,row in enumerate(orbits(graph,group)):
        for bit,sg in enumerate((-1,1)):
            tag=200+2*k+bit
            if tag not in ct.zon:continue
            rec=ct.zon.pop(tag)
            c=Q(rec['Cm'][0][0],rec['den']*len(row))
            assert c>=0
            for i,j in row:
                coeff[i,j]=coeff.get((i,j),Q(0))+sg*c
                masses[i,j]=masses.get((i,j),Q(0))+c
    # Sum both nonnegative weights in the approximation error allowance.
    delta={}
    radial={e:[Q(0),Q(0)] for e in ct.edges}
    for (i,j),w in coeff.items():
        radial[edge(i,j)][0]+=w
        for k in range(22):
            if k in (i,j):continue
            e=edge(i,k)
            radial[e][1]+=masses[i,j]
            t=tuple(sorted((i,j,k)))
            a,b,c=(2-t.index(h) for h in (j,k,i))
            x=linear(ct.pair[e],a)
            y=linear(ct.pair[edge(i,j)],b)
            z=linear(ct.pair[edge(j,k)],c)
            poly=ar.pmul(ar.axis_poly(P[e][0],a),ar.padd(z,ar.pmul(x,y),-1))
            ar.padd(delta.setdefault(t,{}),poly,w)

    def loss(a,b,K):
        # Modified chord comparison, using the same weighted squares.
        extra,err=radial[a,b]
        rec=ct.pair[a,b]
        K=add(K,P[a,b][1],err)
        s=[(rec['s0']+rec['s1'])/2,(rec['s1']-rec['s0'])/2]
        t=add([Q(1)],mul(s,s),-Q(1,2))
        x=smul(sub(t,[rec['mid']]),1/rec['rad'])
        r=sub(add([Q(1)],add([Q(1)],t),extra/2),mul(s,ar.ucompose(K,x)))
        for key,sign in (('lo',1),('hi',-1)):
            if key not in rec['minor']:continue
            V,p=rec['minor'][key]
            sig=[]
            for col in zip(*V):
                u=ar.ucheb_to_mono([Q(c,2**p) for c in col])
                sig=add(sig,mul(u,u))
            r=sub(r,mul([Q(1),Q(sign)],sig))
        rc=ar.umono_to_cheb(r)
        rmin=rc[0]-sum(map(abs,rc[1:]),Q(0))
        return max(Q(0),-rmin/rec['s0'])

    change=Q(0)
    for a,b in ct.edges:
        K=ar.pair_poly(ct,a,b)
        change+=ar.minorant_loss(ct,a,b,K)[0]-loss(a,b,K)
    return delta,change
