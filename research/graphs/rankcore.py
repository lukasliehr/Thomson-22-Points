from checkbase import *
src=264
G=meshset(src)
opts=[(a,b,*sorted(G[a]&G[b])) for a in V for b in sorted(G[a]) if a<b]
def core(m):
    g=meshset(src);opt=[]
    for i,(a,b,c,d) in enumerate(opts):
        if m>>i&1:
            opt.append((a,b,c,d))
            g[a].remove(b);g[b].remove(a)
    return g,opt
def masks(name):
    for line in (HERE/name).read_text().splitlines():
        yield int(line.split()[1])
def rank(L,x):
    g,opt=core(x)
    h=enum(src,g,opt,L)
    if len(h)!=len(L):return
    rows={i:[sum(1<<j for j in q) for q,p in r] for i,r in h.items()}
    center=min((max(t),sum(t),s) for s in range(1<<len(opt)) for t in [[min((m^s).bit_count() for m in r) for i,r in rows.items()]])
    ca=min((max(t),sum(t),s) for s in rows[10157] for t in [[min((m^s).bit_count() for m in r) for i,r in rows.items()]])
    return len(opt),-len(list(aut(g))),center[0],ca[0],center[1],-sum(map(len,h.values())),x,center[2],ca[2]
if __name__=='__main__':
    L=source();del L[11323]
    if len(sys.argv)>2:
        for i in [8867,9329,10152,10155,10425,12037]:del L[i]
    S=[]
    for m in masks(sys.argv[1]):
        k=rank(L,m)
        if k:S.append(k)
    for k in sorted(S)[:12]:print(*k)
