from shapes import *
import sys
L=source();del L[11323];seed=int(sys.argv[1])
def key1(g):
    d=list(map(len,g))
    v=[n+(sum(1<<(4*(d[j]-3)) for j in g[i])) for i,n in enumerate(d)]
    return tuple(sorted(sum(z*w for z,w in zip((1,1<<10),(v[i],sum(v[j] for j in g[i])))) for i in V))
K=defaultdict(list)
for i,g in L.items():K[key1(g)].append(i)
orig=L[seed]
opt=[(a,b,*sorted(orig[a]&orig[b])) for a in V for b in sorted(orig[a]) if a<b]
def labelling(m):
    g=orig
    while m:
        i=(m&-m).bit_length()-1
        g=flip(g,*opt[i]);m^=1<<i
    v=K.get(key1(g),[])
    if len(v)==1:return v[0]
    for i in v:
        if isom(g,L[i]):return i
out=defaultdict(list)
for m in map(int,(HERE/('out'+str(seed))).read_text().split()):
    i=labelling(m)
    if i:out[i].append(m)
print('Rows',len(out),'masks',sum(map(len,out.values())), 'fewest',sorted((len(t),i) for i,t in out.items())[:8])
assert set(out)==set(L)
with open(HERE/f'rows{seed}','w') as f:
 for i in sorted(out,key=lambda j:len(out[j])):
    masks=[]
    for m in sorted(out[i],key=int.bit_count):
        if not any((u&m)==u for u in masks):masks.append(m)
    print(i,len(masks),*masks,file=f)
