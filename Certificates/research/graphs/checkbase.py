from shapes import *
import json
def base(i):
    tab=json.load(open(HERE/f'map4_{i}_1.json'))
    opt=sorted({tuple(a) for q,p in tab.values() for a in q})
    g=meshset(i)
    for a,b,c,d in opt:
        g[a].remove(b);g[b].remove(a)
    return g,opt
def aut(g,h=None):
    if h is None:h=g
    def colors(t):
        d=list(map(len,t))
        return [(d[i],tuple(sorted(d[j] for j in v)),tuple(sorted(len(t[i]&t[j]) for j in v))) for i,v in enumerate(t)]
    A=colors(g);B=colors(h)
    def sub(p,U,W):
        if not U:yield tuple(p[i] for i in V);return
        X={a:[b for b in W if A[a]==B[b] and all((v in g[a])==(w in h[b]) for v,w in p.items())] for a in U}
        i=min(U,key=lambda a:len(X[a]))
        for j in X[i]:
            p[i]=j
            yield from sub(p,U-{i},W-{j})
            del p[i]
    yield from sub({},set(V),set(V))
def enum(s,g,opt,L):
    hit=lookup(L)
    graph=meshset(s)
    r=defaultdict(list)
    for k in range(len(opt)+1):
        for Q in choose(range(len(opt)),k):
            h=graph
            for i in Q:h=flip(h,*opt[i])
            z=hit(h)
            if z:r[z[0]].append((Q,z[1]))
    return r
if __name__=='__main__':
    L=source()
    for i in [12280,12279,264]:
        g,opt=base(i);eq=list(aut(g))
        print(i,Counter(map(len,g)),len(eq),flush=True)
        for h in eq[:5]:print(h)
        H=enum(i,g,opt,L)
        print('n',len(H), sum(map(len,H.values())), 'miss',L.keys()-H.keys(), 'dist',Counter(len(r[0][0]) for r in H.values()),flush=True)
        for j in range(len(opt)):
            for x in [0,1]:
                bad=[q for q in H if all((j in r)!=x for r,p in H[q])]
                if len(bad)<=2:print(opt[j],x,bad)
