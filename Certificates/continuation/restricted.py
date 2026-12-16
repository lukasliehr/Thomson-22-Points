"""Exact lower bounds after the specified weak-edge restrictions have been proved."""
from pathlib import Path
import lzma
import sys
import tempfile

if not __debug__:
    raise RuntimeError("Enable Python assertions")
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT/'third'))
from geometry.verify import Conditional, geometry, c, f, Q, addto
from transport import decode, canonical
from equilibrium import verify as masks


def data(path):
    return decode(lzma.decompress(Path(path).read_bytes()))


def evaluate(path, known):
    w = data(path)
    row = w['row']
    assert type(row) is int and row in {262, 264, 455, 12279, 12280}
    c.check_graph(row)
    c.Checker.root_data.cache_clear()
    f.lowdet()
    geometry()
    orbits = sorted(c.allowed)

    def parse(indices):
        assert indices == sorted(set(indices)) and all(type(i) is int and 0 <= i < len(orbits) for i in indices)
        return {orbits[i] for i in indices}

    prior = parse(w['prior'])
    assert prior <= known[row], 'Missing a prerequisite edge exclusion'
    c.allowed.difference_update(prior)
    with tempfile.TemporaryDirectory() as d:
        raw = Path(d)/'data.xz'
        raw.write_bytes(lzma.compress(canonical(w),preset=0))
        obj = Conditional(raw, row, False)
    obj.initialize()
    obj.counts_and_slopes()
    obj.legendre()
    obj.roots()
    obj.intervals()
    assert next(obj.factors, None) is None
    cut = w['cut']
    rule = None
    if cut is not None:
        S = parse(cut['indices'])
        assert S and S <= c.allowed
        m = sum(c.multiplicity[e] for e in S)
        k, price, sign = cut['min'], cut['price'], cut.get('sign', 1)
        assert type(sign) is int and sign in (-1, 1)
        assert type(price) is int and price >= 0 and type(k) is int and 0 <= k <= m
        # Remove price * sign * (count - k), nonnegative under this hypothesis.
        obj.residual[-1] += sign*price*k
        for e in S:
            addto(obj.residual, obj.weak[e][0], -sign*price*c.multiplicity[e])
        edges = sorted(e for e in c.edges if c.rep(e) in S)
        rule = (edges, sign, k)
    assert all(type(v) in (int,Q) for v in obj.residual.values())
    loss = sum(abs(v) for i,v in obj.residual.items() if i != -1)
    bound = Q(obj.residual[-1]-loss)/obj.unit
    print('row',row,'bound_floor_16',bound*10**16//1, 'excluded condition',rule,flush=True)
    if rule is not None:
        assert bound > c.upper
    return row, bound, rule


if __name__ == '__main__':
    paths = [Path(p) for p in sys.argv[1:]]
    if not paths:
        raise SystemExit('Pass one or more .qx paths')
    rows = {data(p)['row'] for p in paths}
    prereqs = sorted(p for p in (ROOT/'equilibrium/proofs').glob('*.qx') if data(p)['row'] in rows)
    known = masks.replay(prereqs)
    for p in paths:
        evaluate(p,known)
