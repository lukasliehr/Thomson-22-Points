"""Reconcile the 36-row checkpoint with the final Worldstream batch.

The inventory is a byte and graph audit. The default additionally replays all
27 new strict inequalities and the lower bounds for the nine remaining rows.
"""
from pathlib import Path
import argparse
from collections import Counter
import hashlib
import multiprocessing as mp
import os
import sys
import tempfile

if not __debug__:
    raise RuntimeError("Enable Python assertions")
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / 'next/hybrid'))
sys.path.insert(0, str(ROOT / 'third'))
import mesh

INPUT = 'f535cc37008ab0288c22f8d2f3f2afd38a576c0cf7af80607083e5941992248d'
OUTPUT = '6865a0facf032cad2bb8e142727e21b9bdb8f1d57560f36ded85b01cce35447d'
OPEN = [262, 264, 454, 455, 5997, 10154, 12272, 12279, 12280]


def read_ids(path):
    ids = list(map(int, path.read_text().split()))
    assert ids == sorted(set(ids)) and all(i in range(16060) for i in ids)
    return ids


def check_stream(folder, digest, raw):
    ids = read_ids(folder / 'weak.txt')
    g6 = (folder / 'weak.g6').read_bytes()
    assert g6 == b''.join(raw[i] for i in ids)
    assert hashlib.sha256(g6).hexdigest() == digest
    for ext in ('txt', 'g6'):
        assert (folder / ('strong.' + ext)).read_bytes() == b''
    return ids


def inventory():
    raw = mesh.original().splitlines(True)
    previous = ROOT / 'fourth/later'
    before = check_stream(previous, INPUT, raw)
    after = check_stream(HERE, OUTPUT, raw)
    closed = read_ids(HERE / 'closed.txt')
    assert len(before) == 36 and len(closed) == 27 and after == OPEN
    assert sorted(after + closed) == before
    assert {p.name for p in (HERE / 'packed').glob('*.qx')} == {f'{i}.qx' for i in closed}
    # Check that all stages form a disjoint partition of the 160-family checkpoint.
    reduced = read_ids(ROOT / 'third/closed.txt')
    assert len(reduced) == 101 and 10157 in reduced
    for sub in ('fourth/pack', 'fourth/extra/pack', 'fourth/later/pack'):
        reduced.extend(int(p.stem) for p in (ROOT / sub).glob('*.qx'))
    assert sorted(reduced + before) == read_ids(ROOT / 'next/weak.txt')
    assert len(reduced + closed) == len(set(reduced + closed)) == 151
    print('Inventory: 160 = 124 earlier + 27 supplemental + 9 open. Strong stream empty.')
    print('Residual graph6 SHA256', OUTPUT)
    print('Rows', *after)
    print('Group orders', dict(sorted(Counter(len(mesh.group_of(mesh.graph(i))) for i in after).items())))
    return closed, after


def floor_at(i):
    from low import lower
    return i, lower(ROOT / 'third/floors' / f'{i}.xz')


def comparisons(files, jobs):
    # Reuse the checker with no numerical proposal code. Each call initializes
    # the graph and its label orbits afresh. Workers are isolated processes.
    from replay import job, c, verify4, price
    verify4.cut()
    price.validate()
    checked = []
    with mp.get_context('fork').Pool(jobs) as pool:
        for i, log, value in pool.imap(job, files):
            print(log, end='', flush=True)
            assert value > c.upper
            checked.append(i)
    assert checked == [i for i, path in files]
    return checked


def verify(jobs):
    from gmpy2 import mpq as Q
    from transport import batch
    closed, left = inventory()
    with tempfile.TemporaryDirectory() as work:
        tmp = Path(work)
        batch(HERE / 'packed', tmp, jobs, True)
        comparisons([(i, tmp / f'{i}.xz') for i in closed], jobs)
    print('PASS 27 strict weak-family exclusions from the 36-row checkpoint.')
    # The same rational basis tables and signed supports were checked above.
    with mp.get_context('fork').Pool(jobs) as pool:
        floors = dict(pool.imap(floor_at, left))
    assert set(floors) == set(left)
    for i in left:
        print('Row', i, 'lower bound rounded down at scale 10^12', floors[i] * 10**12 // 1)
    worst = min(left, key=floors.get)
    assert floors[worst] > Q(1852555728023, 10**10)
    print('Minimum supplemental bound at row', worst)
    print('PASS 9 weak, 0 all-contact, 9 distinct. Global optimality is open.')


def extend(directory, jobs):
    # For research after this checkpoint. No previous output is overwritten.
    _, left = inventory()
    proposals = sorted(directory.glob('*.xz'), key=lambda p: int(p.stem))
    if not proposals:
        raise ValueError(f'No proposals in {directory}')
    files = [(int(p.stem), p) for p in proposals]
    assert all(i in left and p.name == f'{i}.xz' for i, p in files)
    closed = comparisons(files, jobs)
    print('Additional strict exclusions', *closed)
    print('Remaining original weak IDs', *(i for i in left if i not in closed))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, default=int(os.environ.get('JOBS', 4)))
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--inventory', action='store_true', help='check files and counts only')
    mode.add_argument('--extend', type=Path, help='check new row-numbered .xz files assuming nine remaining')
    args = parser.parse_args()
    assert args.jobs > 0
    if args.inventory:
        inventory()
    elif args.extend:
        extend(args.extend, args.jobs)
    else:
        verify(args.jobs)
