"""Use the original 27 comparisons, skipping the nine superseded floors."""
from pathlib import Path
import os
import sys
import tempfile

if not __debug__:
    raise RuntimeError('Assertions required')
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'finish9'))
from check9 import HERE, comparisons, inventory
from transport import batch

if __name__=='__main__':
    jobs=int(os.getenv('JOBS',6))
    closed,left=inventory()
    with tempfile.TemporaryDirectory() as d:
        work=Path(d)
        batch(HERE/'packed',work,jobs,True)
        checked=comparisons([(i,work/f'{i}.xz') for i in closed],jobs)
    assert checked==closed and len(checked)==27 and len(left)==9
    print('PASS 27 strict comparisons from 36. Superseded floor checks omitted.')
