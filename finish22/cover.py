"""Close boxes by exact arithmetic and take their union under the marking stabilizer."""
import argparse
from contextlib import redirect_stdout
from itertools import product
from pathlib import Path
import hashlib
import io
import multiprocessing as mp
import os
import sys
if not __debug__:
    raise RuntimeError("Enable assertions")
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
from verify import evaluate, c, f, price, B, A, Q, edge_intervals

def source():
    stream=(ROOT/'sparse22/open.tsv').read_bytes()
    assert hashlib.sha256(stream).hexdigest()=='b563e97e1a79608f1bad66d069f7cc5af2cfe9ab1e419ad6bf536118814ee6ed'
    rows=[]
    for line in stream.decode().splitlines()[1:]:
        r,n,d,E=line.split()
        assert int(r)==264 and d=='0'
        W=frozenset(tuple(map(int,x.split('-')))for x in E.split(','))
        c.check_graph(264)
        assert len({tuple(sorted(c.move(e,g)for e in W))for g in c.group})==int(n)
        rows.append(W)
    assert rows==[frozenset([B]),frozenset([A,B])]
    return rows

def worker(path):
    log=io.StringIO()
    with redirect_stdout(log):
        W,box,group,value=evaluate(path)
    assert value>c.upper, (path,log.getvalue())
    return path.name,W,box,group,value,log.getvalue()

def fmt(n):
    v=n*10**16//1
    return f'{v//10**16}.{v%10**16:016d}'

def short(box):
    def milli(v):
        assert v*1000==int(v*1000)
        return int(v*1000)
    return ','.join(f'{a}-{b}-{milli(l)}-{milli(h)}' for (a,b),(l,h) in sorted(box.items()))

def cover(W,tests):
    c.check_graph(264)
    domain=edge_intervals(W,{})
    patches=[]
    for name,w,box,group,value in tests:
        assert w==W and group==c.group and value>c.upper
        assert set(box)<=c.edges-W
        for g in group:
            if {c.move(e,g)for e in W}!=W:continue
            translated={c.move(e,g):q for e,q in box.items()}
            for e,(lo,hi) in translated.items():
                a,b=domain[e]
                assert a<=lo<hi<=b
            patches.append((name,translated))
    assert patches
    # Cover each elementary CLOSED product of adjacent split intervals by
    # one certified box. In particular every threshold tie is retained.
    axes=sorted(set().union(*(set(box)for _,box in patches)))
    intervals=[]
    for e in axes:
        knots=sorted({v for _,box in patches for v in box.get(e,domain[e])}|set(domain[e]))
        intervals.append(list(zip(knots,knots[1:])))
    lines=['cell_in_thousandths\twitness\timage_in_thousandths']
    for cell in product(*intervals):
        coords=dict(zip(axes,cell,strict=True))
        hits=[(name,short(box)) for name,box in patches if all(lo<=coords[e][0] and coords[e][1]<=hi
                     for e,(lo,hi) in box.items())]
        assert hits, ('uncovered',W,short(coords))
        lines.append(short(coords)+'\t'+'\t'.join(min(hits)))
    print('PASS closed interval cover',sorted(W),'boxes',len(tests),'cells',len(lines)-1,
          'least floor',fmt(min(t[-1] for t in tests)),flush=True)
    return '\n'.join(lines)+'\n'

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record',action='store_true')
    parser.add_argument('--jobs',type=int,default=int(os.environ.get("JOBS","5")))
    args=parser.parse_args()
    assert args.jobs>0
    W=source()[0]
    f.cut()
    price.validate()
    files=sorted((HERE/'proofs').glob('*.qx'))
    assert files
    tests=[]
    with mp.get_context('fork').Pool(args.jobs) as pool:
        for name,w,box,group,value,log in pool.imap_unordered(worker,files):
            print(log,end='',flush=True)
            assert w==W
            tests.append((name,w,box,group,value))
    tests.sort()
    table=['witness\tbox_in_thousandths\tbound']
    table.extend(f'{name}\t{short(box)}\t{fmt(value)}' for name,w,box,group,value in tests)
    for name,value in [('cells.tsv',cover(W,tests)),('ledger.tsv','\n'.join(table)+'\n')]:
        path=HERE/name
        if args.record:path.write_text(value)
        assert path.read_text()==value
    print('PASS 59-contact case excluded.')
if __name__=='__main__':main()
