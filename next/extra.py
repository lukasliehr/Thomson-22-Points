"""Recheck a separate directory of additional proofs after verifying the snapshot."""
import argparse,sys,os,subprocess,hashlib,shutil,tempfile
from pathlib import Path
if not __debug__:raise RuntimeError('Assertions required')
HERE=Path(__file__).parent.resolve()
ROOT=HERE.parent
env=dict(os.environ,OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',PYTHONDONTWRITEBYTECODE='1')
def invoke(script,*args,soft=False):
    return subprocess.run([sys.executable,'-B',str(HERE/script),*map(str,args)],env=env,cwd=ROOT,check=not soft).returncode
def ids(p):return list(map(int,p.read_text().split()))
def rows(p):
    data=p.read_bytes()
    parts=data.splitlines(True)
    assert all(len(x)==41 for x in parts) and len(parts)==len(set(parts))
    return parts
def collect(src,out):
    # Proposals from other search jobs are untrusted. Keep a separate copy.
    out.mkdir(parents=True,exist_ok=False)
    (out/'strong').mkdir()
    (out/'weak').mkdir()
    for i in ids(HERE/'weak.txt'):
        p=src/'sweep160/results/weak'/f'{i}.xz'
        if p.is_file():shutil.copyfile(p,out/'weak'/p.name)
    candidate=src/'next/candidate/product/next/candidate/case1.xz'
    if candidate.is_file() and invoke('reference.py',candidate,soft=True)==0:
        shutil.copyfile(candidate,out/'case1.xz')
    for i in ids(HERE/'strong.txt'):
        possibles=[]
        for stem in ('support-','case-'):
            possibles.extend((src/'next/strong').rglob(f'{stem}{i}.xz'))
        for p in sorted(possibles,key=lambda x:('verified' not in x.parts,x.stat().st_size)):
            if invoke('strong/search/accept.py',i,p,soft=True):continue
            for suffix in ('.xz','.json','.force'):
                v=p.with_suffix(suffix)
                if v.exists():shutil.copyfile(v,out/'strong'/v.name)
            break

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('extension',type=Path)
    parser.add_argument('--collect-from',type=Path,help='Prepare a fresh extension from the active Worldstream experiment')
    parser.add_argument('--jobs',type=int,default=3)
    a=parser.parse_args();out=a.extension.resolve()
    weak0=ids(HERE/'weak.txt');strong0=ids(HERE/'strong.txt')
    assert hashlib.sha256((HERE/'weak.g6').read_bytes()).hexdigest()=='6c2816fe4d837143be0e47747f7d1d7cf3a295c6c5fad96a69cdcef3fe676c69'
    assert hashlib.sha256((HERE/'strong/open.g6').read_bytes()).hexdigest()=='9d4fa7c7972436ef1c924a7f78a07ce8fb1e73c806bdf403994e4c2b8e441f68'
    ws=rows(ROOT/'families/weak-open.g6');ss=rows(ROOT/'endgame/strong.g6')
    assert [ws[i] for i in weak0]==rows(HERE/'weak.g6')
    assert [ss[i] for i in strong0]==rows(HERE/'strong/open.g6')
    if a.collect_from:collect(a.collect_from.resolve(),out)
    assert (out/'weak').is_dir() and (out/'strong').is_dir()
    with tempfile.TemporaryDirectory() as td:
        w=Path(td)
        if (out/'case1.xz').exists():
            invoke('reference.py',out/'case1.xz')
            weak0.remove(10157)
        (w/'start.txt').write_text(''.join(f'{i}\n' for i in weak0))
        invoke('hybrid/replay.py','--input',w/'start.txt','--proofs',out/'weak','--jobs',a.jobs,'--out',w/'weak')
        invoke('strong/verify.py','--additional',out/'strong','--out',w/'strong.g6')
        weak=rows(w/'weak.g6');strong=rows(w/'strong.g6')
        assert set(weak)<=set(rows(HERE/'weak.g6')) and set(strong)<=set(rows(HERE/'strong/open.g6'))
        (w/'strong.txt').write_text(''.join(f'{ss.index(x)}\n' for x in strong))
        print('CHECKED weak',len(weak),'strong',len(strong),'distinct',len(set(weak)|set(strong)))
        for name in ('weak.g6','weak.txt','strong.g6','strong.txt'):
            data=(w/name).read_bytes()
            if a.collect_from:(out/name).write_bytes(data)
            assert data==(out/name).read_bytes()
            print(hashlib.sha256(data).hexdigest(),name)
        if weak or strong:print('The global search is still open.')
if __name__=='__main__':main()
