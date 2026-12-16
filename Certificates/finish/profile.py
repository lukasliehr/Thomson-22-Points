"""Audit the residuals and identify every possible relabelling of the target mesh."""
from pathlib import Path
from collections import Counter
import json,itertools,sys,hashlib
if not __debug__: raise RuntimeError("Enable assertions")
ROOT=Path(__file__).resolve().parents[1]
P=list(itertools.combinations(range(22),2))
def decode(row):
    assert len(row)==41 and row[0]==85 and row[-1]==10
    assert min(row[1:-1])>=63 and max(row[1:-1])<=126 and (row[39]-63)%8==0
    bits=''.join(format(v-63,'06b') for v in row[1:-1])
    g=[0]*22
    for b,(i,j) in zip(bits,[(i,j) for j in range(22) for i in range(j)]):
        if b=='1':g[i]|=1<<j;g[j]|=1<<i
    return g
def bits(m):
    while m:
        yield (m&-m).bit_length()-1
        m&=m-1
def isos(g,h):
    # For every possible image of one oriented face the images on adjacent
    # faces are forced, since each edge has exactly two common neighbors.
    i=0;j=next(bits(g[i]));k=next(bits(g[i]&g[j]))
    for a in range(22):
        for b in bits(h[a]):
            for c in bits(h[a]&h[b]):
                p={i:a,j:b,k:c}
                stack=[(i,j,k),(j,k,i),(k,i,j)]
                visited=set();ok=True
                while stack:
                    u,v,w=stack.pop()
                    if (u,v) in visited:continue
                    visited.add((u,v))
                    t=next(bits((g[u]&g[v])^(1<<w)))
                    r=next(bits((h[p[u]]&h[p[v]])^(1<<p[w])))
                    if (t in p and p[t]!=r) or (t not in p and r in p.values()):
                        ok=False;break
                    p[t]=r
                    stack.extend([(u,t,v),(t,v,u)])
                if ok:
                    assert len(p)==len(set(p.values()))==22
                    assert all((g[i]>>j&1)==(h[p[i]]>>p[j]&1) for i,j in P)
                    yield [p[i] for i in range(22)]
def main(path):
    ref=json.loads((ROOT/'local'/'graph.json').read_text())
    target=[sum(b<<i for i,b in enumerate(row)) for row in ref['adjacency']]
    tally=Counter();full=[];found=[]
    source=path.read_bytes()
    assert len(source)%41==0
    for ind in range(len(source)//41):
        row=source[ind*41:(ind+1)*41]
        g=decode(row);d=list(map(int.bit_count,g))
        assert min(d)>=4 and max(d)<=10 and sum(d)==120
        assert all((g[i]&g[j]).bit_count()==2 for i in range(22) for j in bits(g[i]&((1<<i)-1)))
        tally[d.count(4),max(d)]+=1
        if sorted(d)==[5]*12+[6]*10:
            full.append(ind)
            p=list(isos(g,target))
            if p:found.append((ind,len(p),p[0]))
    print('SHA256',hashlib.sha256(source).hexdigest())
    print('n4 / max degree   6      7      8      9     10')
    for j in range(6):print(j,' '*12,*('%6d'%tally[j,i] for i in range(6,11)))
    print('Total',len(source)//41,'degrees 5 and 6 only',len(full))
    print('Zero-based record, isomorphism count and permutation to reference',found)
    assert len(found)==1 and found[0][1]==24
if __name__=='__main__':main(Path(sys.argv[1]) if len(sys.argv)>1 else ROOT/'finish'/'remaining.g6')
