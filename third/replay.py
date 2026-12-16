"""Reopen all four-point certificates on the original 160-mesh input, retaining every failure as open."""
from pathlib import Path
import sys,os,hashlib,time,argparse,subprocess
from contextlib import redirect_stdout
from collections import Counter
import io
import multiprocessing as mp
if not __debug__:raise RuntimeError('Assertions required')
HERE=Path(__file__).parent.resolve()
ROOT=HERE.parent
import verify4
from verify4 import c
import price
def sha(x):return hashlib.sha256(x).hexdigest()
def source():
    ids=(ROOT/'next/weak.txt').read_bytes()
    prev=(ROOT/'next/weak.g6').read_bytes()
    assert sha(ids)=='ab7c0a2edc7b022cfd45cfeb5a86de301237bf7ee39f3840f3b17cc26637bcc2'
    assert sha(prev)=='6c2816fe4d837143be0e47747f7d1d7cf3a295c6c5fad96a69cdcef3fe676c69'
    raw=c.mesh.original()
    src=list(map(int,ids.split()))
    assert len(src)==160 and src==sorted(set(src))
    assert b''.join(raw[i*41:(i+1)*41] for i in src)==prev
    return src,raw
def job(rec):
    i,p=rec
    buffer=io.StringIO()
    with redirect_stdout(buffer):
        v=verify4.verify(p,i)
    return i,buffer.getvalue(),v
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record',action='store_true')
    parser.add_argument('--jobs',type=int,default=int(os.environ.get("JOBS","4")))
    parser.add_argument('--proofs',type=Path,default=HERE/'proofs')
    parser.add_argument('--out',type=Path,default=HERE)
    parser.add_argument('--case1',type=Path,default=HERE/'reference/case1.xz')
    opts=parser.parse_args()
    assert opts.jobs>0
    src,raw=source()
    print('Checking',len(src),'families and the six conditional angle supports.',flush=True)
    verify4.cut()
    price.validate()
    print('PASS signed supports on both cubes',flush=True)
    files=sorted(opts.proofs.glob('*.xz'),key=lambda p:int(p.stem))
    use=[(int(p.stem),p) for p in files]
    left=set(src);accepted=[]
    assert use and all(i in left and p.name==f'{i}.xz' for i,p in use)
    with mp.get_context('fork').Pool(opts.jobs) as pool:
        for i,log,value in pool.imap(job,use):
            print(log,end='',flush=True)
            assert value>c.upper and i in left
            left.remove(i);accepted.append(i)
    if opts.case1.exists() and 10157 in left:
        subprocess.run([sys.executable,'-B',str(ROOT/'next/reference.py'),str(opts.case1.resolve())],cwd=ROOT,check=True)
        left.remove(10157);accepted.append(10157);accepted.sort()
        print('Reference orbit cover accepted for row 10157.')
    assert len(accepted)+len(left)==len(src)
    strong=(ROOT/'next/current-strong.g6').read_bytes().splitlines(True)
    rows=raw.splitlines(True)
    assert len(set(rows))==len(rows)==16060
    assert len(strong)==1 and rows.index(strong[0])==264
    H=Counter(len(c.mesh.group_of(c.mesh.graph(i))) for i in accepted)
    K=Counter(len(c.mesh.group_of(c.mesh.graph(i))) for i in left)
    print('Strict exclusions',len(accepted),'by group order',dict(sorted(H.items())))
    print('Open weak',len(left),'by group order',dict(sorted(K.items())))
    print('Open all-contact',len(strong),'additional distinct meshes',len({rows.index(r) for r in strong}-left))
    print('Distinct open',len(left|{rows.index(r) for r in strong}))
    for name,value in [('closed.txt',''.join(f'{i}\n' for i in accepted).encode()),('remaining.txt',''.join(f'{i}\n' for i in sorted(left)).encode()),('remaining.g6',b''.join(rows[i] for i in sorted(left)))]:
        path=opts.out/name
        if opts.record:
            opts.out.mkdir(exist_ok=True,parents=True)
            path.write_bytes(value)
        assert path.read_bytes()==value
        print(sha(value),name)
    print('PASS restricted post-census replay. Global optimality remains open.')
if __name__=='__main__':main()
