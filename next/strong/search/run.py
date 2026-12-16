"""Generate and independently verify a graph-specific witness on one or more complete graphs."""
import argparse
import hashlib
import os
from pathlib import Path
import resource
import shutil
import subprocess
import sys
import tempfile
import time

HERE=Path(__file__).resolve().parent
APP=HERE.parent
ROOT=APP.parents[1]
SOLVER=HERE/'ref/reduction/day/solver'

def compile_solver(folder,packed=False):
    flags=['-DN22_PACKED'] if packed else []
    src=(SOLVER/'nt.cpp').read_text()
    expr='v * a[l] + u * b[l]'
    assert src.count(expr)==1
    for name in ('nt','jac'):
        p=folder/(name+'.cpp')
        q=src if name=='nt' else src.replace(expr,'(j==k)*a[l] + v*(i==l) + (i==k)*b[l] + u*(j==l)')
        p.write_text(q)
        subprocess.run([os.environ.get('CXX','g++'),'-std=c++20','-O3','-march=native','-ffast-math',*flags,'-fPIC','-shared',str(p),'-o',str(folder/(name+'.so'))],check=True)

def solve(i,args,env):
    out=args.out
    env=env.copy()
    env['RECORD']=str(i)
    for k in ('N22_ESTIMATE','N22_PRICES','N22_PLAIN','N22_FORCE','N22_FAR_ORDER'):env.pop(k,None)
    if args.estimate:env['N22_ESTIMATE']='1'
    if args.plain:env['N22_PLAIN']='1'
    if args.forces:env['N22_FORCE']='1'
    if args.prices:env['N22_PRICES']=str(args.prices.resolve())
    wd=Path(tempfile.mkdtemp(prefix=f'row-{i}-',dir=out))
    print("Work directory",wd,flush=True)
    def run(script,*params,check=True):
        print('Running',script,*params,flush=True)
        return subprocess.run([sys.executable,'-B','-u',str(HERE/script),*map(str,params)],env=env,cwd=wd,check=check).returncode
    env['N22_FIT_DEGREE']=str(min(args.degree,args.fit_order))
    if args.seed:
        seed=args.seed.resolve()
        if Path(str(seed)+'.price').exists():env['N22_PRICES']=str(seed)+'.price'
        run('target.py',seed)
        env['N22_PRICES']=str(wd/'seed.supports')
    stages=1 if args.plain else args.fit+1
    for stage in range(stages):
        name='step'+str(stage)
        L=args.zonal if stage==0 else (args.refit_zonal or args.zonal)
        D=args.degree if stage==0 else (args.refit_degree or args.degree)
        if args.far_order:env['N22_FAR_ORDER']=str(args.far_order)
        if args.enrich and not args.estimate:
            run('enrich.py',name,min(args.fit_order,D))
            env['N22_PRICES']=str(wd/(name+'.bundle'))
        if args.prices_only:
            run('prepare.py',out/f'prices-{i}.json')
            return 'prepared'
        run('trial.py',name,D,L)
        if args.estimate:
            return 'estimated'
        archive=wd/(name+'.cert.json.gz')
        if archive.exists():
            stem=('case-' if args.plain else 'support-')+str(i)
            cert=wd/(stem+'.xz')
            if not args.plain:shutil.copyfile(wd/(name+'.price'),cert.with_suffix('.json'))
            if args.forces:shutil.copyfile(wd/(name+'.force'),cert.with_suffix('.force'))
            for drop,bits in ((2e-5,27),(1e-7,34),(0,42)):
                run('compact.py',archive,cert,drop,bits)
                if run('accept.py',i,cert,check=False)==0:
                    accepted=out/'verified'
                    accepted.mkdir(exist_ok=True)
                    if not args.plain:
                        shutil.copyfile(cert.with_suffix('.json'),accepted/(stem+'.json'))
                    if args.forces:shutil.copyfile(cert.with_suffix('.force'),accepted/(stem+'.force'))
                    elif (accepted/(stem+'.force')).exists(): (accepted/(stem+'.force')).unlink()
                    shutil.copyfile(cert,accepted/cert.name)
                    print('Verified files',accepted,flush=True)
                    return 'verified'
            print('All packed proposals failed exact verification.',flush=True)
        if stage+1<stages and (wd/(name+'.npy')).exists():
            env['N22_FIT_DEGREE']=str(min(args.refit_degree or args.degree,args.fit_order))
            run('target.py',name)
            env['N22_PRICES']=str(wd/(name+'.supports'))
        else:
            break
    return 'open'

def main():
    if not __debug__:raise RuntimeError('Enable assertions')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('rows',nargs='*',type=int,help='zero-based row indices in endgame/strong.g6, defaulting to current open rows')
    parser.add_argument('--out',type=Path,required=True,help='work directory for intermediate files and verified proposals')
    parser.add_argument('--degree',type=int,choices=(4,6,8,10),default=4)
    parser.add_argument('--zonal',type=int,default=14)
    parser.add_argument('--refit-degree',type=int,choices=(4,6,8,10))
    parser.add_argument('--refit-zonal',type=int)
    parser.add_argument('--fit-order',type=int,choices=(4,6),default=6,help='maximal degree for refitted angle minorants')
    parser.add_argument('--fit',type=int,default=1,help='number of support refits following the first trial')
    parser.add_argument('--forces',action='store_true',help='include stationarity at each directed contact')
    parser.add_argument('--plain',action='store_true',help='ordinary labelled comparison, without face angles')
    parser.add_argument('--prices',type=Path,help='start from the supplied angular minorants for this row')
    parser.add_argument('--far-order',type=int,choices=(1,2,3,4),help='cap angular order plus radial degree on noncontacts for a smaller trial')
    parser.add_argument('--enrich',action='store_true',help='include extra supports near an estimated embedding')
    parser.add_argument('--packed',action='store_true',help='use LAPACK rectangular full packed storage for the dense system')
    parser.add_argument('--threads',type=int,default=1)
    parser.add_argument('--memory-gib',type=float,default=24.0,help='stop if the estimated solver memory exceeds this value')
    parser.add_argument('--seed',type=Path,help='refit from an existing solve prefix before the first full solve')
    parser.add_argument('--prices-only',action='store_true',help='write and check the angular support polynomials and stop before the full solve')
    parser.add_argument('--estimate',action='store_true',help='construct the first model and report matrix size without Newton iteration')
    args=parser.parse_args()
    src=(ROOT/'endgame/strong.g6').read_bytes()
    assert hashlib.sha256(src).hexdigest()=='c6611a956fd2317717178ae24e7ed34aa2973c47f150de17b3169300e07e18f1'
    assert args.threads>0 and args.memory_gib>0 and args.fit>=0
    assert 1<=args.zonal<100 and (args.refit_zonal is None or 1<=args.refit_zonal<100)
    if args.prices_only:assert not args.plain and not args.estimate
    if args.enrich:assert not args.plain
    if args.forces:assert not args.plain and max(args.zonal,args.refit_zonal or 0)<=24
    if not args.rows:
        cases=src.splitlines(keepends=True)
        args.rows=[cases.index(x) for x in (APP/'open.g6').read_bytes().splitlines(keepends=True)]
    assert all(0<=i<62 for i in args.rows)
    if args.seed:
        assert len(args.rows)==1 and not args.plain and not args.estimate
    if args.prices:assert len(args.rows)==1 and not args.plain
    args.out=args.out.resolve()
    args.out.mkdir(parents=True,exist_ok=True)
    env=os.environ.copy()
    env.update(N22_PACKED=str(int(args.packed)),N22_THREADS=str(args.threads),N22_MEMORY=str(args.memory_gib),PYTHONDONTWRITEBYTECODE='1')
    for k in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS','RAYON_NUM_THREADS'):env[k]=str(args.threads)
    env['PYTHONPATH']=os.pathsep.join(map(str,(SOLVER,APP,ROOT/'refs/T18/Certificates/N18/bridge')))
    state={}
    with tempfile.TemporaryDirectory() as td:
        folder=Path(td)
        compile_solver(folder,args.packed)
        env['N22_LIB']=td
        for i in args.rows:
            start=time.monotonic()
            usage=resource.getrusage(resource.RUSAGE_CHILDREN)
            try:
                state[i]=solve(i,args,env)
            except subprocess.CalledProcessError:
                state[i]='failed'
            end=resource.getrusage(resource.RUSAGE_CHILDREN)
            cpu=(end.ru_utime+end.ru_stime)-(usage.ru_utime+usage.ru_stime)
            print('RESULT',i,state[i],'seconds',round(time.monotonic()-start,2),'CPU seconds',round(cpu,2),'largest child RSS so far (Linux KiB)',end.ru_maxrss,flush=True)
    print('Summary',state)
    if any(v=='failed' for v in state.values()):return 2
    if any(v=='open' for v in state.values()):return 1
    return 0
if __name__=='__main__':sys.exit(main())
