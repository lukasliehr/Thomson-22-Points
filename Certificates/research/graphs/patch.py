from rankcore import *
def orient(g):
    a=0;b=min(g[a]);c=min(g[a]&g[b]);todo=[(a,b,c)]
    R={}
    while todo:
        a,b,c=todo.pop()
        if (a,b) in R:
            assert R[a,b]==c
            continue
        for u,v,w in [(a,b,c),(b,c,a),(c,a,b)]:
            R[u,v]=w
            z,=(g[u]&g[v])-{w}
            todo.append((v,u,z))
    assert len(R)==120
    return R
def inputs():
    L=source();return {i:L[i] for i in [*map(int,(ROOT/'fourth/weak.txt').read_text().split()),10157]}
def orders(g,e,rev):
    a,b,c,d=e if not rev else e[2:]+e[:2]
    F=[set((a,b,c)) for a,b,c in choose(V,3) if b in g[a] and c in g[a]&g[b]]
    prog=[(c,a,b),(d,b,a)]
    s=set(e)
    def step(rem):
        if len(rem)>len(V)-len(s):
            for i,f in enumerate(rem):yield from step(rem[i+1:]+rem[:i])
        elif len(rem)==18:
            live=s.copy();rows=prog.copy()
            while True:
                A=[f for f in rem if len(f&live)==2]
                if not A:break
                f=A[0];rows.append((*(f-live),*sorted(f&live)));live.update(f)
            if len(live)==22:yield rows
    for group in choose(F,18):
        yield from step(list(group))
def pattern(G,path):
    R=orient(G)
    return [(v,a,b) if R[a,b]==v else (v,b,a) for v,a,b in path]
def locate(T,prog):
    for (x,y),z in T.items():
        for k in (0,1):
            p={prog[0][1]:x,prog[0][2]:y}
            if k:p={prog[0][1]:y,prog[0][2]:x}
            seen=1<<x|1<<y
            for v,a,b in prog:
                A,B=(p[b],p[a]) if k else (p[a],p[b])
                j=T.get((A,B))
                if j is None or seen>>j&1:break
                seen|=1<<j;p[v]=j
            else:
                assert len(p)==len(V)
                return [p[i] for i in V]
def tryseed(L,m):
    g,opt=core(m);H=enum(src,g,opt,L)
    T={i:orient(v) for i,v in L.items()}
    for j,e in enumerate(opt):
        for rev in [False,True]:
            missing=[i for i in L if not any((j in q)==rev for q,p in H[i])]
            ref=flip(L[src],*e) if rev else L[src]
            best=100
            for steps in orders(g,e,rev):
                f=pattern(ref,steps)
                err=[]
                for i in missing:
                    if not locate(T[i],f):err.append(i)
                    if len(err)>=best:break
                if len(err)<best:
                    best=len(err);example=err;best_order=f
                    if not best:
                        print('UNIVERSAL',m,j,rev,f,flush=True)
                        S={i:locate(T[i],f) for i in L}
                        assert all(S.values())
                        (HERE/'all.json').write_text(json.dumps((f,S)))
                        return True
            if best<100:print('start',j,rev,'miss',len(missing),'best',best,example,flush=True)
if __name__=='__main__':
    L=inputs()
    for m in [5084212105510944]:
        if tryseed(L,m):break
