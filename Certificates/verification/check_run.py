"""Reconcile a transcript with the graph streams and both endpoint checkers.

This checks the run record. It cannot replace the underlying arithmetic.
The optional argument is an unmodified transcript of bash replay.sh --full.
"""
import csv
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import re
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")

ROOT = Path(__file__).resolve().parents[1]
RUNS = ROOT / 'verification/runs'
CUT = Fraction('185.28753615')
TRANSCRIPT = Path(sys.argv[1]) if len(sys.argv)>1 else RUNS/'full.log'


def checkpoints(log):
    expected = [
        'PASS Gram radius .0749',
        'PASS  Gram radius < 0.056726666',
        'PASS ordered residual streams',
        'PASS N=22: stationary',
        'PASS one common neighbor excluded 435 515',
        'PASS degrees 4..7',
        'PASS H <= 0 at 19/40',
        'PASS covering cosine strictly greater than 817/1000',
        'PASS lower support vertices 81801',
        'plantri58.tar.gz: OK',
        '62083314 total',
        'f7ddaea5a17fb7cb07de83180a447db2d3930352f6caf9e7f0b8a4554dd1212d',
        'total 62083314 excluded 61968551 unresolved 114763',
        'total 114763 excluded 16481 unresolved 98282',
        'possible complete, excluding reference 22473',
        'proved 734 remaining 99',
        'proved 36 remaining 63',
        'Unresolved complete meshes 62',
        'tested 98282 proved 77743 remaining 20539',
        'tested 20539 proved 4479 remaining 16060',
        'PASS selected replay through the archived residual lists',
        'PASS 16060 input, 10334 removed, 5726 open',
        'PASS 5726 input 5365 excluded 361 open',
        'PASS input 361 excluded 156 unresolved 205',
        'PASS input 205 excluded 27 unresolved 178',
        'PASS input 178 excluded 12 unresolved 166',
        'Remaining weak 160 distinct triangulations 160',
        'PASS post-census replay through the reported lists',
        'PASS weak 36 all-contact 0 distinct remaining 36',
        'PASS 27 strict comparisons from 36.',
        'PASS from nine with 40 comparisons',
        '119 weak-set orbits.',
        'PASS 2 orbits. Open mesh IDs 264',
        'PASS residual lists and all requested arithmetic checks.',
        'PASS 17 products, 231 unordered pairs, 60 contacts.',
        'PASS closed interval cover [(8, 15)] boxes 8 cells 64',
        'PASS 59-contact case excluded.',
        'PASS 264, weak {(3,11),(8,15)}',
        'PASS both remaining markings excluded. No unresolved competitors under the starting assumptions of --full.'
    ]
    offset=0
    for marker in expected:
        where=log.find(marker,offset)
        assert where>=0, ('absent or out of sequence', marker)
        offset=where+len(marker)
    print('PASS',len(expected),'ordered milestones from the local comparison through both final covers.')


def streams(log):
    counts={'maps/residual.g6':114763,'finish/remaining.g6':98282,
            'finish/full-left.g6':21575,'sieve/allstrong.g6':833,
            'sieve/strong-open.g6':99,'sieve/strong.g6':63,
            'endgame/strong.g6':62,'families/weak.g6':20539,'families/weak-open.g6':16060}
    screen=log[log.index('plantri58.tar.gz: OK'):]
    for name,n in counts.items():
        raw=(ROOT/name).read_bytes()
        assert len(raw)==41*n
        assert sha256(raw).hexdigest() in screen, name
    print('PASS all nine residual stream lengths and digests.')


def ledger(log):
    found={}
    for name,value in re.findall(r'^(\S+\.qx) (?:bound16 |cuts .*?bound_floor_16 )(\d+)',log,re.M):
        assert name not in found
        found[name]=Fraction(int(value),10**16)
    return found


def last():
    with (ROOT/'finish22/ledger.tsv').open() as source:
        expected={row['witness']:Fraction(row['bound']) for row in csv.DictReader(source,delimiter='\t')}
    expected.update({'lo8.qx':Fraction('185.2876871715395050'),'hi8.qx':Fraction('185.2880082220720764')})
    assert len(expected)==10 and min(expected.values())>CUT
    named=(RUNS/'last.log').read_text()
    assert ledger(named)==expected
    direct=(RUNS/'direct.log').read_text()
    rows=re.findall(r'^(\S+\.qx) \d+ \d+ (\d+)$',direct,re.M)
    assert len(rows)==len(expected) and {r[0] for r in rows}==set(expected)
    assert all(Fraction(int(v),10**16)>CUT for _,v in rows)
    print('PASS both arithmetic implementations strictly exceed U on the same ten boxes.')
    return expected


def main():
    log=TRANSCRIPT.read_text()
    assert not re.search(r'Traceback|AssertionError|FAILED|UNPROVED',log)
    checkpoints(log)
    streams(log)
    assert ledger(log)==last()
    print('PASS the full transcript and the separate replay agree on all ten floors.')


if __name__=='__main__':
    main()
