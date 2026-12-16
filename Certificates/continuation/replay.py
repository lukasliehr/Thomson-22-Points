"""Reconcile the nine original weak meshes with the supplemental comparisons."""
from collections import defaultdict
from contextlib import redirect_stdout
from pathlib import Path
import argparse
import io
import json
import multiprocessing as mp
import os
import subprocess
import sys
import tempfile

if not __debug__:
    raise RuntimeError('Enable Python assertions')
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0,str(ROOT))
sys.path.insert(0,str(ROOT/'third'))
from structure import inventory
from markings import report
import restricted
from equilibrium import verify as masks
from geometry import verify as joint
import verify4
from verify4 import c, Q
from transport import unpack
import low
import price

# No input other than a checked strict comparison can remove a whole family.
STANDARD = (HERE/'pack', HERE/'floors')
JOINT = (ROOT/'geometry/proofs', HERE/'joint', ROOT/'geometry/floors')


def fmt(q):
    n = q*10**16//1
    return f'{n//10**16}.{n%10**16:016d}'


def ordinary(p):
    i = int(p.stem)
    assert p.name==f'{i}.qx'
    with tempfile.TemporaryDirectory() as d:
        dest=Path(d)
        unpack((p,dest))
        raw=dest/f'{i}.xz'
        if p.parent==STANDARD[0]:
            return verify4.verify(raw,i)
        assert p.parent==STANDARD[1]
        return low.lower(raw)


def run(job):
    row, files, prerequisites = job
    buf = io.StringIO()
    known = {row: set(prerequisites)}
    bounds, closures, counts, ledger = [], [], [], []
    with redirect_stdout(buf):
        for mode, name in files:
            path = ROOT/name
            if mode=='mask':
                assert restricted.data(path)['row']==row
                v = masks.verify(path, known)
            elif mode in ('rule','limited'):
                i,v,rule=restricted.evaluate(path,known)
                assert i==row and (rule is not None)==(mode=='rule')
                if rule:
                    edges, sign, k=rule
                    if sign==1 and k==1:
                        known[row].update(c.rep(e) for e in edges)
                    else:
                        counts.append(rule)
                else:
                    bounds.append(v)
            else:
                assert int(path.stem)==row and path.name==f'{row}.qx'
                if path.parent in STANDARD:
                    v=ordinary(path)
                else:
                    assert path.parent in JOINT
                    v=joint.verify(path,row) if mode=='closed' else joint.lower(path,row)
                if mode=='closed':
                    closures.append(v)
                else:
                    assert mode=='floor'
                    bounds.append(v)
            if mode in ('closed','rule','mask'):
                assert v>c.upper
            ledger.append((row,mode,name,fmt(v)))
        c.check_graph(row)
        strong=sorted(e for e in c.edges if c.rep(e) in known[row])
    return row,buf.getvalue(),known[row],strong,counts,bounds,closures,ledger


def tasks(rows):
    jobs = {i:[] for i in rows}
    dirs=[(STANDARD[0],'closed'),(JOINT[0],'closed'),(JOINT[1],'closed'),
          (STANDARD[1],'floor'),(JOINT[2],'floor'),(ROOT/'equilibrium/proofs','mask'),
          (HERE/'limited','limited'),(HERE/'rules','rule')]
    for directory, mode in dirs:
        for p in sorted(directory.glob('*.qx')):
            if mode in {'mask','rule','limited'}:
                i=restricted.data(p)['row']
            else:
                i=int(p.stem)
            assert type(i) is int and i in jobs
            jobs[i].append((mode,str(p.relative_to(ROOT))))
    return jobs


def verify_all(jobs, njobs):
    """Keep the contact induction on each mesh sequential. After it,
    each of the restricted witnesses can be checked independently."""
    first, later = [], []
    for row, files in jobs.items():
        chain = [entry for entry in files if entry[0]=='mask']
        if chain:
            first.append((row, chain, set()))
        for entry in files:
            if entry[0] in ('closed','floor'):
                first.append((row, [entry], set()))
            elif entry[0] != 'mask':
                later.append((row,entry))
    first.sort(key=lambda t:-len(t[1]))
    proved=defaultdict(set)
    strong=defaultdict(set)
    counts=defaultdict(list)
    bounds=defaultdict(list)
    closures=defaultdict(list)
    ledger={}
    def collect(results):
        for row,log,reps,contacts,rules,lows,passes,entries in results:
            print(log,end='',flush=True)
            proved[row].update(reps)
            strong[row].update(contacts)
            counts[row].extend(rules)
            bounds[row].extend(lows)
            closures[row].extend(passes)
            for i,mode,name,value in entries:
                assert i==row and name not in ledger
                ledger[name]=(i,mode,name,value)
    with mp.get_context('fork').Pool(njobs) as pool:
        collect(pool.imap_unordered(run,first))
        second=[(i,[entry],proved[i].copy()) for i,entry in later]
        collect(pool.imap_unordered(run,second))
    answers={}
    for row,files in jobs.items():
        assert len(closures[row])<=1 and bool(closures[row])!=bool(bounds[row])
        v=max(bounds[row] or closures[row])
        strict=bool(closures[row])
        record=dict(strong=sorted(strong[row]),excluded=sorted(counts[row]))
        answers[row]=(strict,v,record,[ledger[name] for mode,name in files])
        print('Checked row',row,'strict exclusion' if strict else 'floor',fmt(v))
    return answers


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs',type=int,default=int(os.environ.get('JOBS',4)))
    parser.add_argument('--record',action='store_true',help='write the new exact ledger, restrictions and counts')
    args=parser.parse_args()
    assert args.jobs>0
    closed,left=inventory()
    # The degree-five sector bound is needed only for the final marking count.
    subprocess.run([sys.executable,'-B',str(ROOT/'next/spectral/geometry.py')],check=True)
    verify4.cut()
    price.validate()
    print('PASS signed supports on both cubes',flush=True)
    jobs=tasks(sorted(closed+left))
    answers=verify_all(jobs,args.jobs)
    assert sorted(i for i,a in answers.items() if a[0])==closed
    assert sorted(i for i,a in answers.items() if not a[0])==left
    records={i:answers[i][2] for i in left}
    from force_inverse import test
    test(records)
    table='row\ttest\tfile\tlower_bound\n'
    for i in sorted(answers):
        for fields in answers[i][3]:
            table+='\t'.join(map(str,fields))+'\n'
    from orbits import check as verify_orbits
    from settings import table as settings_table
    results={'ledger.tsv':table, 'restrictions.json':json.dumps(records,separators=(',',':'))+'\n',
             'markings.tsv':report(records), 'settings.tsv':settings_table()}
    verify_orbits(records,results['markings.tsv'],args.record)
    for name,value in results.items():
        path=HERE/name
        if args.record:
            path.write_text(value)
        assert path.read_text()==value
    print(results['markings.tsv'],end='')
    worst=min(left,key=lambda i:answers[i][1])
    print('Smallest new lower bound at',worst,fmt(answers[worst][1]))
    assert answers[worst][1]>Q(18526743849154,10**11)
    print('PASS additional whole-family exclusions',*closed)
    print('PASS',len(left),'weak, 0 all-contact. Open weak IDs',*left)


if __name__ == '__main__':
    main()
