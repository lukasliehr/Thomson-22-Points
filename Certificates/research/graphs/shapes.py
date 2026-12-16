"""Find explicit maps between sphere triangulations differing by diagonal replacements."""
from pathlib import Path
import sys
from itertools import combinations as choose, permutations
from collections import Counter,defaultdict
if not __debug__:raise RuntimeError('Assertions required')
HERE=Path(__file__).parent.resolve()
ROOT=HERE.parents[1]
sys.path.insert(0,str(ROOT/'next/hybrid'))
import mesh
V=mesh.V
def meshset(i):return [set(j for j in V if r[j]) for r in mesh.graph(i)]
def key(g):
    d=list(map(len,g))
    return tuple(sorted((d[i],tuple(sorted(d[j] for j in g[i]))) for i in V))
def roothash(g):
    d=list(map(len,g))
    a=[(d[i],tuple(sorted(d[j] for j in g[i]))) for i in V]
    u=min(V,key=lambda i:(a.count(a[i]),a[i]))
    v=min(g[u],key=lambda i:(a.count(a[i]),a[i]))
    w=min(g[u]&g[v],key=lambda i:(a.count(a[i]),a[i]))
    return [(i,j,k) for i in V if a[i]==a[u] for j in g[i] if a[j]==a[v] for k in g[i]&g[j] if a[k]==a[w]]
def isom(g,h):
    if key(g)!=key(h):return
    f=roothash(g)[0]
    for b in roothash(h):
        p=dict(zip(f,b));todo=[f,(f[1],f[2],f[0]),(f[2],f[0],f[1])]
        while todo:
            u,v,w=todo.pop()
            s=g[u]&g[v]-{w};t=h[p[u]]&h[p[v]]-{p[w]}
            if len(s)!=1 or len(t)!=1:break
            x,=s;y,=t
            if len(g[x])!=len(h[y]) or p.get(x,y)!=y:break
            if x not in p:
                p[x]=y
                todo.extend([(u,x,v),(x,v,u)])
        else:
            if len(p)==len(V) and sorted(p.values())==list(V) and all({p[j] for j in g[i]}==h[p[i]] for i in V):return tuple(p[i] for i in V)
def flip(g,a,b,c,d):
    assert {c,d}<=(g[a]&g[b]) and b in g[a] and d not in g[c]
    h=list(g)
    h[a]=g[a]-{b};h[b]=g[b]-{a};h[c]=g[c]|{d};h[d]=g[d]|{c}
    return h
def options(g):
    for a in V:
        if len(g[a])<=4:continue
        for b in sorted(g[a]):
            if b<=a or len(g[b])<=4:continue
            c,d=sorted(g[a]&g[b])
            if d in g[c] or g[c]&g[d]!={a,b} or max(len(g[c]),len(g[d]))>=7:continue
            yield a,b,c,d
def lookup(L):
    by=defaultdict(list)
    for i in L:by[key(L[i])].append(i)
    def test(g):
        for i in by.get(key(g),()):
            p=isom(g,L[i])
            if p is not None:return i,p
    return test
def near(L):
    search=lookup(L)
    adj={i:{} for i in L}
    for i,g in L.items():
        for q in options(g):
            z=search(flip(g,*q))
            if z:
                j,p=z
                if i!=j:adj[i].setdefault(j,(q,p))
    assert all(i in adj[j] for i in L for j in adj[i])
    return adj
def connected(adj):
    rem=set(adj)
    groups=[]
    while rem:
        todo={min(rem)}
        comp=set()
        while todo:
            v=todo.pop();comp.add(v);todo.update(set(adj[v])-comp)
        groups.append(sorted(comp));rem-=comp
    return sorted(groups,key=len,reverse=True)
def source():
    ids=list(map(int,(ROOT/'third/remaining.txt').read_text().split()))+[10157,11323]
    return {i:meshset(i) for i in ids}
if __name__=='__main__':
    L=source();A=near(L)
    print(connected(A))
    for i,g in L.items():
        d=list(map(len,g))
        print(i,d.count(4),d.count(7),len(A[i]),sorted(A[i]))
