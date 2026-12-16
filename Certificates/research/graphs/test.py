from shapes import *
import time
def edits(g,upto):
    d=list(map(len,g))
    sides=[(a,b,*sorted(g[a]&g[b])) for a in V for b in sorted(g[a]) if a<b]
    masks=[{(a,c) if a<c else (c,a) for a in e[:2] for c in e[2:]} for e in sides]
    can=[[j for j in range(i+1,len(sides)) if sides[j][:2] not in masks[i] and sides[j][2:]!=sides[i][2:]] for i in range(len(sides))]
    def generate(start,qs,g,d):
        if not (min(d)<4 or max(d)>7 or d.count(4)+d.count(7)>2 or d.count(7)>1):
            yield qs,g
        if len(qs)==upto:return
        for i in start:
            a,b,c,f=sides[i]
            e=d.copy();e[a]-=1;e[b]-=1;e[c]+=1;e[f]+=1
            if len(qs)+1==upto and (min(e)<4 or max(e)>7 or e.count(4)+e.count(7)>2 or e.count(7)>1):continue
            yield from generate([j for j in can[i] if j in start],qs+[sides[i]],flip(g,a,b,c,f),e)
    yield from generate(range(len(sides)),[],g,d)
def table(g,L,n):
    search=lookup(L)
    T=defaultdict(list)
    for qs,h in edits(g,n):
        if any(len(h[a]&h[b])!=2 for a,b,c,d in qs for a,b in [(c,d)]):continue
        z=search(h)
        if z:T[z[0]].append((qs,z[1]))
    return T
if __name__=='__main__':
    L=source(); n=int(sys.argv[1])
    for i in list(map(int,sys.argv[2:])) or [12280,10157,12279,264,9329]:
        t=time.time();T=table(L[i],L,n)
        print(i,Counter(min(len(q) for q,p in v) for v in T.values()),'missing',sorted(set(L)-set(T)),'seconds',time.time()-t,flush=True)
