"""Finite case cover by translated labelled implications on the short work list."""
from collections import Counter
import json
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError('Assertions required')
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
sys.path[:0]=[str(ROOT),str(ROOT/'continuation')]
from inequalities.check_fixed import evaluate, lower, c, f
from continuation.replay import fmt
from patterns import ROWS, mesh
# Both the numerical proposal code and the angle certifier define angles.py.
sys.path.insert(0,str(ROOT/'third/cones'))

# Exactly the tests needed after the three generating functions to put
# every remaining contact graph on the same four vertex-disjoint cells.
SHAPE={'combo15','dual11','th1118','th23','corner','left0','left3',
       'isolatedD','mix6-13','mix8-9','mix9-10','mix13-19','no19-21','yes19-21'}


def implication(path,strict):
    row,bound,weak,ban,mask,k,group=(evaluate if strict else lower)(path)
    assert row in ROWS
    # Return the explicit union of its images under the full group.
    result=set()
    for g in group:
        def image(S):
            return tuple(sorted(c.move(e,g) for e in S))
        result.add((image(weak),image(ban),image(mask),k))
    return row,sorted(result),bound


def branch(path):
    row,conditions,bound=implication(path,True)
    assert bound>c.upper
    return row,conditions,fmt(bound)


def floor(path):
    row,conditions,bound=implication(path,False)
    assert bound<=c.upper, 'Move a strict exclusion to branches and recheck'
    return row,conditions,bound


def parse(text):
    return {tuple(map(int,s.split('-'))) for s in text.split(',')}


def covers(W,conditions):
    # A true marking uses precisely W as its insertion set.
    return any(set(weak)<=W and not W.intersection(ban) and len(W.intersection(mask))>=k
               for weak,ban,mask,k in conditions)


def describe(items):
    return json.dumps(items,separators=(',',':'))


def bounds(pool,table):
    """Every remaining representative must be covered by an exact comparison."""
    files=sorted((HERE/'bounds').glob('*.qx'))
    tests=dict(zip((p.name for p in files),pool.map(floor,files),strict=True))
    out=['row\tweak_edges\tcertificate\tbound']
    used=set()
    lows=[]
    for line in table.decode().splitlines()[1:]:
        r,_,_,s=line.split()
        W=parse(s)
        choices=[(v,name) for name,(i,conditions,v) in tests.items()
                 if i==int(r) and covers(W,conditions)]
        assert choices, ('Missing a verified energy comparison',r,s)
        value,name=max(choices)
        lows.append(value)
        used.add(name)
        out.append(f'{r}\t{s}\t{name}\t{fmt(value)}')
    assert used==set(tests)
    if lows:
        assert min(lows)>c.Q(18528408950788,10**11)
        print('PASS verified lower bound on every residual case',fmt(min(lows)))
    return {'bounds.tsv': ('\n'.join(out)+'\n').encode()}


def filter_list(table,branches):
    head,*entries=table.decode().splitlines()
    out=[head]
    coverage=['row\ttest\torbit_indices_within_row\tbound\ttranslations']
    counts=Counter()
    for i in ROWS:
        work=[line for line in entries if int(line.split('\t')[0])==i]
        hit=set()
        for name,(j,conditions,bound) in sorted(branches.items()):
            if j!=i:
                continue
            which=[k for k,line in enumerate(work) if covers(parse(line.split('\t')[3]),conditions)]
            assert which, name
            coverage.append(f'{i}\t{name}\t{",".join(map(str,which))}\t{bound}\t{describe(conditions)}')
            hit.update(which)
        for k,line in enumerate(work):
            if k in hit:
                continue
            out.append(line)
            counts[i]+=1
    print('Remaining marking orbits by row',dict(counts))
    live=sorted(counts)
    print('PASS',sum(counts.values()),'orbits. Open mesh IDs',*live)
    return {
        'open.tsv': ('\n'.join(out)+'\n').encode(),
        'cover.tsv': ('\n'.join(coverage)+'\n').encode(),
        'open.g6': b''.join(mesh.original()[41*i:41*(i+1)] for i in live),
        'open.txt': ''.join(f'{i}\n' for i in live).encode(),
    }


def verify(pool,table,paths,shape=False):
    f.cut()
    files=sorted(p for p in paths if not shape or p.stem in SHAPE)
    assert SHAPE<={p.stem for p in files}
    proofs={p.name:v for p,v in zip(files,pool.map(branch,files),strict=True)}
    if not shape:
        # Check the earlier theorem independently of further labelled cuts.
        check_shape(table,proofs)
    return filter_list(table,proofs)


def check_shape(table,proofs):
    from contacts import verify as contact_graphs
    print('Four-cell stage using only the 14 structural branch comparisons.')
    brief=filter_list(table,{n:v for n,v in proofs.items() if Path(n).stem in SHAPE})
    assert brief['open.txt']==b'264\n12279\n' and len(brief['open.tsv'].splitlines())==21
    files=contact_graphs(brief['open.tsv'])
    assert len({line.split(b'\t')[0] for line in files['contacts.tsv'].splitlines()[1:]})==11
    print('Further labelled exclusions follow.')
