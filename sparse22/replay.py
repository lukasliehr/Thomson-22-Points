"""Exact dependency-aware replay of the small graphs, with optional energy floors."""
from contextlib import redirect_stdout
from collections import defaultdict
from pathlib import Path
from itertools import combinations as choose
import argparse
import copy
import hashlib
import io
import json
import multiprocessing as mp
import os
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path[:0] = [str(ROOT/'continuation'),str(ROOT)]
from continuation import replay as old
from restricted import evaluate, c, f, data
from close455.replay import verify as close455
from inequalities import check_fixed
from patterns import ROWS, B12279, verify as patterns, mesh
from cover import verify as verify_cover, bounds
from contacts import verify as contact_graphs
from two import verify as two_cells

OLD_DIGEST='acdeb3f36395dfc27c57ef402905df1e3f5888c07a5f9699df1494aec07f86fa'
PROOFS=ROOT/'inequalities/proofs'


def handoff():
    filename=ROOT/'continuation/restrictions.json'
    raw=filename.read_bytes()
    assert hashlib.sha256(raw).hexdigest()==OLD_DIGEST
    return {int(i):s for i,s in json.loads(raw).items()}


def shorten(pool,records):
    """From nine, omit obsolete floors, both 455 count cuts and the old enumeration."""
    closed,left=old.inventory()
    jobs=old.tasks(sorted(closed+left))
    start=[]
    after=[]
    for i,entries in jobs.items():
        chain=[v for v in entries if v[0]=='mask']
        if chain:
            start.append((i,chain,set()))
        for mode,path in entries:
            if mode=='closed':
                start.append((i,[(mode,path)],set()))
            if mode=='rule' and (i!=455 or Path(path).stem.startswith('455-strong')):
                after.append((i,[(mode,path)]))
    start.sort(key=lambda t:-len(t[1]))
    asserted=defaultdict(set)
    passed=[]
    contacts=defaultdict(set)
    cuts=defaultdict(list)
    n=0
    def collect(jobs):
        nonlocal n
        for i,log,reps,strong,rules,floors,closures,ledger in pool.imap_unordered(old.run,jobs):
            print(log,end='',flush=True)
            assert not floors
            n+=len(ledger)
            passed.extend([i]*len(closures))
            asserted[i].update(reps)
            contacts[i].update(strong)
            cuts[i].extend(rules)
    collect(start)
    collect([(i,entries,asserted[i].copy()) for i,entries in after])
    assert sorted(passed)==closed and sorted(records)==left
    for i in left:
        assert sorted(contacts[i])==list(map(tuple,records[i]['strong']))
        if i!=455:
            assert json.loads(json.dumps(sorted(cuts[i])))==records[i]['excluded']
    print('PASS from nine with',n,'comparisons. All required old contact and count hypotheses proved.')


def confirmed(i,record):
    c.check_graph(i)
    strong=set(map(tuple,record['strong']))
    known={c.rep(e) for e in strong}
    assert known<=c.allowed and {e for e in c.edges if c.rep(e) in known}==strong
    return known


def comparison(job):
    kind,name,records=job
    path=ROOT/name
    log=io.StringIO()
    outcome=None
    with redirect_stdout(log):
        if kind=='close':
            i=455
            v=close455(records[i])
        elif kind in ('name','pair'):
            i,v,weak,ban,mask,k,group=check_fixed.evaluate(path)
            assert i in ROWS and not mask and k==0
            assert ban<=set(map(tuple,records[i]['strong']))
            assert len(weak)==(1 if kind=='name' else 2)
            outcome=sorted({tuple(sorted(c.move(e,g) for e in weak)) for g in group})
        else:
            w=data(path)
            i=w['row']
            assert i in ROWS
            known=confirmed(i,records[i])
            if kind=='empty':
                # Suppose every edge in this orbit strong. A strict comparison
                # implies that the orbit must contain at least one insertion.
                assert i==262 and path.stem in ('nod5','nod24')
                rep=sorted(c.allowed)[int(path.stem[3:])]
                assert rep not in known
                known.add(rep)
                outcome=(sorted(e for e in c.edges if c.rep(e)==rep),-1,0)
            j,v,rule=evaluate(path,{i:known})
            assert i==j and ((rule is None)==(kind=='empty'))
            if rule is not None:
                assert kind=='count'
                outcome=rule
        assert v>c.upper
    return i,kind,name,v,outcome,log.getvalue()


def layers():
    def item(mode,path):
        return mode,str(path.relative_to(ROOT))
    a=[item('close',ROOT/'close455/455.qx')]
    a += [item('name',path) for path in sorted((HERE/'named').glob('*.qx'))]
    a += [item('name',PROOFS/(label+'.qx')) for label in ('fix3','fix2d6')]
    b=[item('name',PROOFS/'fix39.qx'),item('name',HERE/'further/w03.qx')]
    b += [item('count',HERE/'cuts'/name) for name in ('fixed21.qx','fixed30.qx')]
    d=[item('count',HERE/'cuts/cent15.qx')]
    d += [item('count',HERE/'further'/name) for name in ('max14.qx','both5.qx','both16.qx')]
    d += [item('pair',p) for p in sorted((HERE/'further').glob('twin*.qx'))]
    d += [item('empty',HERE/'end'/name) for name in ('nod5.qx','nod24.qx')]
    return a,b,d


def shrink(pool,records):
    proofs=[]
    closed=[]
    pairs=set()
    chain=layers()
    for step,files in enumerate(chain):
        # A worker may rely only on proofs from a strictly earlier layer.
        before=copy.deepcopy(records)
        for i,kind,name,v,info,log in pool.imap_unordered(comparison,[(k,n,before) for k,n in files]):
            print(log,end='',flush=True)
            proofs.append((i,step,kind,name,old.fmt(v)))
            if kind=='close':
                closed.append(i)
            elif kind=='pair':
                assert i==12279
                pairs.update(info)
            elif kind=='name' or (kind=='count' and info[1:]==(1,1)):
                edges={e for e, in info} if kind=='name' else set(info[0])
                new=set(map(tuple,records[i]['strong']))|edges
                records[i]['strong']=[list(e) for e in sorted(new)]
            else:
                assert kind in ('count','empty')
                E,s,k=info
                rem=set(E)-set(map(tuple,records[i]['strong']))
                records[i]['excluded'].append([[list(e) for e in sorted(rem)],s,k])
    assert closed==[455] and pairs==set(choose(sorted(B12279),2))
    records.pop(455)
    records[12279]['excluded'].append([[list(e) for e in sorted(B12279)],1,2])
    for rec in records.values():
        rec['excluded'].sort()
    assert sorted(records)==ROWS
    return sorted(proofs)


def outputs(records,proofs):
    counts,table,profile,common=patterns(records)
    print(counts,end='')
    out={'markings.tsv':counts.encode(),'profile.tsv':profile.encode(),'orbits.tsv':table,
         'restrictions.json':(json.dumps(records,separators=(',',':'),sort_keys=True)+'\n').encode(),
         'weak.g6':b''.join(mesh.original()[41*i:41*(i+1)] for i in ROWS),
         'weak.txt':''.join(f'{i}\n' for i in ROWS).encode(),
         'common.txt':''.join(f'{a} {b}\n' for a,b in sorted(common)).encode()}
    lines=['row\tlayer\ttest\tcertificate\tbound']
    lines+=['\t'.join(map(str,p)) for p in proofs]
    out['ledger.tsv']=('\n'.join(lines)+'\n').encode()
    return out


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record',action='store_true')
    parser.add_argument('--from-nine',action='store_true')
    parser.add_argument('--core',action='store_true',help='Omit the independent energy floors')
    parser.add_argument('--shape',action='store_true',help='Stop at the 56-contact theorem, skipping floors and later cuts')
    parser.add_argument('--jobs',type=int,default=int(os.environ.get('JOBS','6')))
    args=parser.parse_args()
    assert args.jobs>0 and not ((args.core or args.shape) and args.record)
    floors=not (args.core or args.shape)
    f.cut()
    old.price.validate()
    records=handoff()
    with mp.get_context('fork').Pool(args.jobs) as pool:
        if args.from_nine:
            shorten(pool,records)
        proofs=shrink(pool,records)
        results=outputs(records,proofs)
        results.update(verify_cover(pool,results['orbits.tsv'],(HERE/'branches').glob('*.qx'),args.shape))
        if floors:
            results.update(bounds(pool,results['open.tsv']))
    assert set(map(int,results['open.txt'].split()))<={264,12279}
    results.update(contact_graphs(results['open.tsv']))
    if args.shape:
        assert len(results['open.tsv'].splitlines())==21
        assert len({r.split(b'\t')[0] for r in results['contacts.tsv'].splitlines()[1:]})==11
        print('PASS four-cell theorem only, 20 marking orbits and 11 contact graphs.')
        return
    assert results['open.txt']==b'264\n'
    results.update(two_cells(results['open.tsv']))
    for name,value in results.items():
        if args.record:
            (HERE/name).write_bytes(value)
        assert (HERE/name).read_bytes()==value, name
    print('PASS residual lists and all requested arithmetic checks.')


if __name__=='__main__':
    main()
