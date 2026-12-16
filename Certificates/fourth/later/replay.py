"""Reproduce the supplemental counts. Requires the 42-mesh replay."""
from pathlib import Path
import tempfile,sys,os,subprocess
from hashlib import sha256
from collections import Counter
if not __debug__:raise RuntimeError('Assertions required')
HERE=Path(__file__).parent.resolve()
ROOT=HERE.parents[1]
sys.path.insert(0,str(ROOT/'fourth'))
import atlas
base=ROOT/'fourth/extra'
raw=atlas.mesh.original().splitlines(True)
prior=list(map(int,(base/'weak.txt').read_text().split()))
assert sorted(set(prior))==prior and len(prior)==42 and 264 in prior
G=(base/'weak.g6').read_bytes()
assert b''.join(raw[i] for i in prior)==G
assert sha256(G).hexdigest()=='0ce8e584d0fa3128b3f4b021ca1996342cddc945f6f0393722851eb718f50086'
assert raw[264]==(ROOT/'endgame/strong.g6').read_bytes().splitlines(True)[2]==(ROOT/'fourth/strong.g6').read_bytes()
env=dict(os.environ,OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',PYTHONDONTWRITEBYTECODE='1')
def check(*args):
    subprocess.run([sys.executable,'-B',*map(str,args)],env=env,cwd=ROOT,check=True)
with tempfile.TemporaryDirectory() as work:
    w=Path(work)
    check('third/transport.py',HERE/'pack', w/'q','--unpack')
    check('third/replay.py','--proofs',w/'q','--case1',w/'none','--out',w,'--record','--jobs',6)
    closed=set(map(int,(w/'closed.txt').read_text().split()))
    assert closed<=set(prior)
    weak=sorted(set(prior)-closed)
    strong=[264]
    if (HERE/'solid/264.qx').exists():
        check('third/transport.py',HERE/'solid',w/'s','--unpack')
        check('third/verify4.py','--strong',w/'s/264.xz')
        strong=[]
    ids=sorted(set(weak)|set(strong))
    for label,seq in [('weak',weak),('strong',[2] if strong else []),('meshes',ids)]:
        ar=strong if label=='strong' else seq
        for ext,contents in [('txt',''.join(f'{i}\n' for i in seq).encode()),('g6',b''.join(raw[i] for i in ar))]:
            f=HERE/(label+'.'+ext)
            if '--record' in sys.argv:f.write_bytes(contents)
            assert f.read_bytes()==contents
            print(sha256(contents).hexdigest(),f.name)
    print('New weak exclusions',sorted(closed))
    print('Symmetry order counts',dict(sorted(Counter(len(atlas.mesh.group_of(atlas.mesh.graph(i))) for i in ids).items())))
    print('Degree profiles',dict(sorted(Counter((s.count(4),s.count(7)) for s in [list(map(len,atlas.adj(atlas.graph(i)))) for i in ids]).items())))
    print('PASS weak',len(weak),'all-contact',len(strong),'distinct remaining',len(ids))
