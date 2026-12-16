"""Absolute per-mesh lower bounds. No row exclusions or changes to the energy cutoff."""
from pathlib import Path
import sys
import verify4 as f
from gmpy2 import mpq as Q
def lower(name):
    p=Path(name)
    i=int(p.stem)
    c=f.c
    c.check_graph(i);c.Checker.root_data.cache_clear()
    f.lowdet()
    obj=f.Four(p,i,False)
    obj.initialize()
    obj.counts_and_slopes()
    obj.legendre()
    obj.roots()
    obj.intervals()
    assert next(obj.factors,None) is None
    assert all(type(v) in (int,Q) for v in obj.residual.values())
    assert obj.empty_charge>=0
    # Undo the only term that requires one or more insertions, leaving
    # a bound valid under either branch. No stabilizer cancellation is needed.
    loss=sum(abs(v) for i,v in obj.residual.items() if i!=-1)
    return Q(obj.residual[-1]-loss-obj.empty_charge)/obj.unit
if __name__=='__main__':
    f.cut()
    for path in sys.argv[1:]:
        q=lower(path)
        print(path,q*10**12//1,flush=True)
