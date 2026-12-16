"""Index the final streams after verifying both branches. All indices are zero-based."""
from pathlib import Path
import sys,hashlib,json
from collections import Counter
if not __debug__:raise RuntimeError('Assertions required')
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
sys.path.insert(0,str(ROOT/'finish'))
from profile import decode,isos

def stream(path):
    raw=Path(path).read_bytes()
    l=raw.splitlines(keepends=True)
    assert len(l)==len(set(l)) and all(len(r)==41 for r in l)
    return l

def indices(parent,rows):
    lookup={r:j for j,r in enumerate(parent)}
    x=[lookup[r] for r in rows]
    assert x==sorted(set(x))
    return x

def labels(name,vals):
    return {'path':name,'sha256':hashlib.sha256(vals).hexdigest()}

def main():
    save='--record' in sys.argv
    base=stream(ROOT/'families/weak-open.g6')
    solid=stream(ROOT/'endgame/strong.g6')
    assert len(base)==16060 and len(solid)==62
    final=stream(HERE/'strong/open.g6')
    full=indices(solid,final)
    weak=stream(HERE/'cells/after.g6')
    verified=stream(Path(sys.argv[1]).with_suffix('.g6'))
    live=indices(base,verified)
    assert live==list(map(int,Path(sys.argv[1]).with_suffix('.txt').read_text().split()))
    hybrid=sorted(int(p.stem) for p in (HERE/'hybrid/proofs').glob('*.xz') if base[int(p.stem)] in weak)
    assert verified==[r for r in weak if r not in {base[i] for i in hybrid}]
    ref=json.loads((ROOT/'local/graph.json').read_text())['adjacency']
    g=[sum(int(x)<<i for i,x in enumerate(r)) for r in ref]
    assert len(list(isos(decode(base[10157]),g)))==24
    if (HERE/'candidate/case1.xz').exists() and 10157 in live:live.remove(10157)
    finalweak=[base[i] for i in live]
    # The same mesh may need two disjoint proofs. Count it once for a census.
    both=[i for i in live if base[i] in final]
    lookup={r:i for i,r in enumerate(base)}
    cross={i:lookup.get(solid[i]) for i in full}
    hist=Counter();degrees=Counter()
    for i in live:
        G=decode(base[i])
        hist[len(list(isos(G,G)))]+=1
        d=list(map(int.bit_count,G));degrees[(d.count(4),max(d))]+=1
    print('Strong',len(full),full,'in the 62-row stream. Mesh indices in the 16060-row stream',cross)
    print('Weak',len(live),'overlap',len(both),'distinct',len(set(finalweak)|set(final)))
    print('Group orders',dict(sorted(hist.items())))
    print('Degree-four count, maximum degree',dict(sorted(degrees.items())))
    print('Remaining reference mesh',10157 in live,'second numerical trial',11323 in live)
    print('Additional exact moment exclusions',hybrid)
    for name,val in [('weak.g6',b''.join(finalweak)),('weak.txt',''.join('%d\n'%i for i in live).encode()),('strong.txt',''.join('%d\n'%i for i in full).encode())]:
        if save:(HERE/name).write_bytes(val)
        assert val==(HERE/name).read_bytes()
        print(hashlib.sha256(val).hexdigest(),name)
    if final or finalweak:print('OPEN. No global exclusion from nonempty streams.')
    else:print('No records left. Review the geometric implications and all prior verification steps.')
if __name__=='__main__':main()
