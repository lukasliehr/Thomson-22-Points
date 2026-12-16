"""Regression check for the optional zero-moment simplification."""
from contextlib import redirect_stdout
from pathlib import Path
import io
import lzma
import multiprocessing as mp
import sys
import tempfile

if not __debug__:
    raise RuntimeError('Assertions required')
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from inequalities.check_fixed import c, f, read, lower, remove_empty_states
from transport import encode
from verify4 import Q


def show(v):
    a,b=divmod(int(v*10**16//1),10**16)
    return f'{a}.{b:016d}'


def run(filename):
    data=read(filename)
    assert data['fixed'].pop('exact_states') is True
    with tempfile.TemporaryDirectory() as d,redirect_stdout(io.StringIO()):
        raw=Path(d)/'before.qx'
        raw.write_bytes(lzma.compress(encode(data),preset=0))
        before=lower(raw)
        after=lower(filename)
    assert before[0]==after[0]==264 and before[2:]==after[2:]
    assert before[1]<=after[1]
    if filename.stem=='onlyA':
        assert before[1]<c.upper<after[1]
    else:
        assert Q(18528408950788,10**11)<after[1]<c.upper
    # The required partition of the mesh must fail if a single status
    # is missing, even before reading any moment coordinates.
    W=after[2]
    strong=c.edges-W
    strong.remove(min(strong))
    try:
        remove_empty_states(None,W,strong)
    except AssertionError:
        pass
    else:
        raise AssertionError('Incomplete hypothesis accepted')
    return filename.name,show(before[1]),show(after[1])


if __name__=='__main__':
    f.cut()
    files=[HERE/'branches/onlyA.qx',HERE/'bounds/oneD10.qx',HERE/'bounds/double8.qx']
    with mp.get_context('fork').Pool(3) as pool:
        print('certificate\tordinary floor\tfloor with exact states')
        for r in pool.map(run,files):
            print(*r,sep='\t')
    print('PASS all three comparisons. Missing status rejected.')
