"""Reconcile per-batch receipts with the actual graph6 streams.

Default mode reads the published TSV. Optional regeneration takes a preserved
census working directory with the per-batch .log and .left files. This is a
count and data check. Use the full replay to redo the inequalities.
"""
from pathlib import Path
from hashlib import sha256
from fractions import Fraction
import argparse
import csv
import re

if not __debug__:
    raise RuntimeError("Enable assertions")
ROOT = Path(__file__).resolve().parents[1]
TABLE = ROOT/'verification/runs/batches.tsv'
STAGES = [
    ('maps/batch',      'b', 226, 62083314, 'maps/residual.g6'),
    ('finish/chunks',   's',  58,   114763, 'finish/remaining.g6'),
    ('finish/chunks2',  'f',  29,    22473, 'finish/full-left.g6'),
    ('sieve/chunks',    'a',  27,    21575, 'sieve/allstrong.g6'),
    ('sieve/trees',     'b',  13,      833, 'sieve/strong-open.g6'),
    ('sieve/deeper',    'c',  17,       99, 'sieve/strong.g6'),
    ('families/chunks', 'w', 179,    98282, 'families/weak.g6'),
    ('families/again',  'w', 129,    20539, 'families/weak-open.g6'),
]
HEADER = ['batch','tested','excluded','retained','least_energy_if_reported','retained_sha256']


def collect(work):
    lines = [HEADER]
    for folder,prefix,total,_,_ in STAGES:
        for i in range(total):
            stem=f'{folder}/{prefix}{i:03d}'
            log=(work/(stem+'.log')).read_text()
            floor='-'
            if folder.startswith('families'):
                n,d,r,floor=re.search(r'tested (\d+).*?proved (\d+) remaining (\d+) least checked energy (\S+)',log).groups()
            elif folder=='sieve/chunks':
                n,d,r=re.search(r'checked (\d+) excluded (\d+).*?need more (\d+)',log).groups()
            elif folder.startswith('sieve/'):
                d,r=re.search(r'proved (\d+) remaining (\d+)',log).groups()
                n=str(int(d)+int(r))
            else:
                n,d,r=re.search(r'records (\d+) removed (\d+) remain (\d+)',log).groups()
            out=(work/(stem+'.left')).read_bytes()
            assert len(out)==41*int(r) and int(n)==int(d)+int(r)
            lines.append([stem,n,d,r,floor,sha256(out).hexdigest()])
    return lines


def check(rows):
    assert rows[0]==HEADER and len(rows)==679
    remaining=iter(rows[1:])
    for folder,prefix,count,expected,name in STAGES:
        data=(ROOT/name).read_bytes()
        offset=tested=excluded=0
        for i in range(count):
            stem,n,d,r,floor,digest=next(remaining)
            assert stem==f'{folder}/{prefix}{i:03d}'
            n,d,r=map(int,(n,d,r))
            assert 0<=d<=n and n==d+r and n>0
            if folder.startswith('families'):
                assert Fraction(floor)>Fraction('185.28753615')
            else:
                assert floor=='-'
            end=offset+41*r
            assert end<=len(data) and sha256(data[offset:end]).hexdigest()==digest
            tested+=n
            excluded+=d
            offset=end
        assert tested==expected and offset==len(data)
        print('PASS',folder,count,'batches',tested,'inputs',excluded,'excluded',offset//41,'retained')
    assert next(remaining,None) is None


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--collect',type=Path,help='Build TSV on stdout from preserved batch output.')
    args=parser.parse_args()
    if args.collect:
        for row in collect(args.collect):
            print(*row,sep='\t')
    else:
        with TABLE.open() as f:
            check(list(csv.reader(f,delimiter='\t')))
