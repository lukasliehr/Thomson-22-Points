"""Recheck the weak exclusions found after the 47-mesh release without changing the prior files."""
from pathlib import Path
import tempfile,os,sys,subprocess
if not __debug__:raise RuntimeError('Assertions required')
HERE=Path(__file__).parent.resolve()
ROOT=HERE.parents[1]
sys.path.insert(0,str(ROOT/'fourth'))
import atlas
src=set(atlas.source())-{atlas.REF}
assert len(src)==47 and 264 in src
with tempfile.TemporaryDirectory() as work:
    w=Path(work)
    env=dict(os.environ,OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',PYTHONDONTWRITEBYTECODE='1')
    def run(*cmd):subprocess.run([sys.executable,'-B',*map(str,cmd)],env=env,cwd=ROOT,check=True)
    run('third/transport.py',HERE/'pack', w/'q','--unpack')
    run('third/replay.py','--proofs',w/'q','--case1',w/'none','--out',w,'--record','--jobs',5)
    closed=set(map(int,(w/'closed.txt').read_text().split()))
    assert closed=={5994,6672,6678,6926,7128} and closed<=src
    ids=sorted(src-closed)
    assert len(ids)==42 and 264 in ids
    rows=atlas.mesh.original().splitlines(True)
    for name,value in [('weak.txt',''.join(f'{i}\n' for i in ids).encode()),('weak.g6',b''.join(rows[i] for i in ids))]:
        if '--record' in sys.argv:(HERE/name).write_bytes(value)
        assert (HERE/name).read_bytes()==value
    print('PASS 47 to 42 weak, 1 all-contact included, 42 distinct.')

from profiles import profile
profile(ids)
