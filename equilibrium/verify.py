"""Verify one or more conditional weak-edge exclusions in original graph labels."""
from pathlib import Path
import lzma
import sys
import tempfile
from collections import defaultdict

if not __debug__:
    raise RuntimeError("Enable assertions")

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'third'))
import verify4
from verify4 import c, Q, addto
from transport import decode, canonical


class Conditional(verify4.Four):
    def intervals(self):
        super().intervals()
        # If at least k members of H are weak, subtract the nonnegative
        # price times (sum_{e in H} m_e - k). The inherited proof works
        # in units 2^(2 bits). Cells use the full automorphism group.
        price, k, H = self.condition
        self.residual[-1] += price*k
        self.empty_charge += price*k
        for e in H:
            addto(self.residual, self.weak[e][0], -price*c.multiplicity[e])


def verify(path, known):
    w = decode(lzma.decompress(path.read_bytes()))
    row = w['row']
    assert type(row) is int and row in {262,264,454,455,5997,10154,12272,12279,12280}
    c.check_graph(row)
    c.Checker.root_data.cache_clear()
    verify4.lowdet()
    orbits = sorted(c.allowed)
    def parse(L):
        assert L == sorted(set(L)) and all(type(i) is int and i in range(len(orbits)) for i in L)
        return {orbits[i] for i in L}
    cond = w['condition']
    prior, H = parse(cond['prior']), parse(cond['set'])
    assert prior <= known[row] and not (prior & H)
    c.allowed.difference_update(prior)
    k, price, divisor = cond['min'], cond['price'], cond['divisor']
    assert type(k) is int and 1 <= k <= sum(c.multiplicity[e] for e in H)
    assert type(price) is int and price >= 0 and type(divisor) is int and divisor > 0
    with tempfile.TemporaryDirectory() as d:
        raw = Path(d)/'data.xz'
        raw.write_bytes(lzma.compress(canonical(w),preset=0))
        obj = Conditional(raw,row,False)
        obj.condition = Q(price, divisor), k, H
        floor = obj.check()
    labels = sorted(e for e in c.edges if c.rep(e) in H)
    print(f'row {row} has at most {k-1} weak among {len(labels)} edges',labels)
    if k==1:
        known[row].update(H)
    return floor


def replay(paths=None):
    """Return each mesh's certified strong edge representatives."""
    verify4.cut()
    known = defaultdict(set)
    if paths is None:
        paths = sorted((Path(__file__).parent/'proofs').glob('*.qx'))
    assert paths
    for p in paths:
        verify(Path(p),known)
    return known


def main():
    known = replay(sys.argv[1:] or None)
    for row in sorted(known):
        c.check_graph(row)
        orbits = sorted(c.allowed)
        marked = sorted(orbits.index(e) for e in known[row])
        n = sum(c.multiplicity[e] for e in c.allowed)
        strong = sum(c.multiplicity[e] for e in known[row])
        print(f'row {row}: {n} eligible positions, {strong} proved strong, {n-strong} left', marked)
    print('PASS conditional restrictions only. No entire family is removed.')


if __name__ == '__main__':
    main()
