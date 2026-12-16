"""Append individual whole-graph certificates after the four-strong-row checkpoint."""
from pathlib import Path
import subprocess,sys,hashlib
if not __debug__:raise RuntimeError('Assertions required')
HERE=Path(__file__).parent.resolve()
ROOT=HERE.parent
work=HERE/'strong/additional'
def read(p):return p.read_bytes().splitlines(True)
s=read(ROOT/'endgame/strong.g6')
q=read(HERE/'strong/open.g6')
w=read(HERE/'weak.g6')
assert len(s)==62 and len(q)==4 and len(w)==160 and set(q)<=set(w)
assert hashlib.sha256(b''.join(q)).hexdigest()=='9d4fa7c7972436ef1c924a7f78a07ce8fb1e73c806bdf403994e4c2b8e441f68'
assert hashlib.sha256(b''.join(w)).hexdigest()=='6c2816fe4d837143be0e47747f7d1d7cf3a295c6c5fad96a69cdcef3fe676c69'
for file in sorted(work.glob('*.xz')):
    tag,i=file.stem.split('-');i=int(i)
    assert tag in ('case','support') and 0<=i<62 and s[i] in q
    subprocess.run([sys.executable,'-B',str(HERE/'strong/search/accept.py'),str(i),str(file)],cwd=ROOT,check=True)
    q.remove(s[i])
orig=read(ROOT/'families/weak-open.g6')
rem=[s.index(a) for a in q]
print('Remaining strong',len(rem),'rows',rem,'corresponding weak indices',[orig.index(a) for a in q])
print('Remaining weak',len(w),'distinct triangulations',len(set(w)|set(q)))
for name,data in [('current-strong.g6',b''.join(q)),('current-strong.txt',''.join(f'{i}\n' for i in rem).encode())]:
    if '--record' in sys.argv:(HERE/name).write_bytes(data)
    assert data==(HERE/name).read_bytes()
    print(hashlib.sha256(data).hexdigest(),name)
