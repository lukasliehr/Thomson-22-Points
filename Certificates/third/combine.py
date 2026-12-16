"""Recheck an optional later extension without changing the archived proof."""
from pathlib import Path
import argparse,sys,os,subprocess,tempfile,shutil,hashlib
if not __debug__:raise RuntimeError('Assertions required')
HERE=Path(__file__).parent.resolve()
ROOT=HERE.parent
env=dict(os.environ,OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',PYTHONDONTWRITEBYTECODE='1')
def invoke(script,*args,soft=False):
    return subprocess.run([sys.executable,'-B',str(ROOT/script),*map(str,args)],env=env,cwd=ROOT,check=not soft).returncode
def ids(p):return list(map(int,p.read_text().split()))
def rows(p):
    data=p.read_bytes()
    parts=data.splitlines(True)
    assert all(len(x)==41 for x in parts) and len(parts)==len(set(parts))
    return parts
def collect(src,out,weak,strong):
    out.mkdir(parents=True,exist_ok=False)
    for name in ('quad','hybrid','strong'):(out/name).mkdir()
    s=src/'third/stage/Thomson22'
    for i in weak:
        f=src/'sweep160/results/weak'/f'{i}.xz'
        if f.is_file():shutil.copyfile(f,out/'hybrid'/f.name);continue
        proposals=list(s.glob(f'*/proofs/{i}.xz'))+list(s.glob(f'resolve/*/proofs/{i}.xz'))
        if proposals:shutil.copyfile(min(proposals,key=lambda x:x.stat().st_size),out/'quad'/f'{i}.xz')
    p=src/'next/candidate/product/next/candidate/case1.xz'
    if 10157 in weak and p.is_file() and invoke('next/reference.py',p,soft=True)==0:
        shutil.copyfile(p,out/'case1.xz')
    solid=s/'single2/solid/264.xz'
    if 2 in strong and solid.is_file() and invoke('third/verify4.py','--strong',solid,soft=True)==0:
        (out/'solid').mkdir()
        shutil.copyfile(solid,out/'solid/264.xz')
        strong=[i for i in strong if i!=2]
    for i in strong:
        for name in ('case','support'):
            found=list((src/'next/strong').rglob(f'{name}-{i}.xz'))
            for v in sorted(found,key=lambda x:('verified' not in x.parts,x.stat().st_size)):
                if invoke('next/strong/search/accept.py',i,v,soft=True):continue
                for ext in ('.xz','.json','.force'):
                    q=v.with_suffix(ext)
                    if q.exists():shutil.copyfile(q,out/'strong'/q.name)
                break
            else:continue
            break
def main():
    arg=argparse.ArgumentParser(description=__doc__)
    arg.add_argument('extension',type=Path)
    arg.add_argument('--collect-from',type=Path)
    arg.add_argument('--jobs',type=int,default=5)
    opts=arg.parse_args();out=opts.extension.resolve()
    weak=ids(HERE/'remaining.txt');strong=ids(ROOT/'next/current-strong.txt')
    w0=rows(ROOT/'families/weak-open.g6');s0=rows(ROOT/'endgame/strong.g6')
    assert [w0[i] for i in weak]==rows(HERE/'remaining.g6')
    assert [s0[i] for i in strong]==rows(ROOT/'next/current-strong.g6')
    if opts.collect_from:collect(opts.collect_from.resolve(),out,weak,strong)
    assert all((out/x).is_dir() for x in ('quad','hybrid','strong'))
    with tempfile.TemporaryDirectory() as name:
        d=Path(name)
        if (out/'case1.xz').exists() and 10157 in weak:
            invoke('next/reference.py',out/'case1.xz')
            weak.remove(10157)
        q={int(v.stem) for v in (out/'quad').glob('*.xz')}
        if q:
            invoke('third/replay.py','--proofs',out/'quad','--out',d,'--case1',d/'no_case1','--record','--jobs',opts.jobs)
            assert set(ids(d/'closed.txt'))==q
            weak=[i for i in weak if i not in q]
        (d/'input.txt').write_text(''.join(f'{i}\n' for i in weak))
        invoke('next/hybrid/replay.py','--input',d/'input.txt','--proofs',out/'hybrid','--jobs',opts.jobs,'--out',d/'final')
        weak=ids(d/'final.txt')
        if (out/'solid/264.xz').exists():
            assert 2 in strong and s0[2]==w0[264]
            invoke('third/verify4.py','--strong',out/'solid/264.xz')
            strong.remove(2)
        for p in (out/'strong').glob('*.xz'):
            k,i=p.stem.split('-');i=int(i)
            assert k in ('case','support') and i in strong
            invoke('next/strong/search/accept.py',i,p)
            strong.remove(i)
        print('CHECKED weak',len(weak),'strong',len(strong),'distinct',len({w0[i] for i in weak}|{s0[i] for i in strong}))
        for label,S,T in [('weak',weak,w0),('strong',strong,s0)]:
            for ext,data in [('txt',''.join(f'{i}\n' for i in S).encode()),('g6',b''.join(T[i] for i in S))]:
                p=out/(label+'.'+ext)
                if opts.collect_from:p.write_bytes(data)
                assert p.read_bytes()==data
                print(hashlib.sha256(data).hexdigest(),p.name)
    if weak or strong:print('The global search is still open.')
if __name__=='__main__':main()
