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
def locs(T,prog):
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
                yield tuple(p[i] for i in V)
def possible(G,path):
 T=orient(G)
 return {frozenset((i,j) for i,j in choose(V,2) if p[j] in G[p[i]]):p for p in locs(T,path)}
def solve(L,P,k=48):
 D={i:possible(G,P) for i,G in L.items()}
 if not all(D.values()):return
 A=sorted(D,key=lambda i:len(D[i]))
 def recurse(C,u):
  nonlocal k
  if len(C)<k:return
  if u==len(A):
   k=len(C)
   yield C;return
  sets=sorted({C&X for X in D[A[u]] if len(C&X)>=k},key=len,reverse=True)
  prior=[]
  for U in sets:
   if len(U)<k:break
   if any(U<=f for f in prior):continue
   yield from recurse(U,u+1);prior.append(U)
 return D,recurse(frozenset(choose(V,2)),0)
if __name__=='__main__':
 L=inputs();P,S=json.load(open(HERE/'all.json'))
 D,A=solve(L,P)
 print('lengths',Counter(map(len,D.values())),'sets',[(len(X),len(set.union(*(set(min(D[i],key=lambda e:(-len(e&X),sorted(e)))) for i in L)))) for X in A][:15])
