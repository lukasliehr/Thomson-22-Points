"""Generate and independently verify row certificates. Run after bash build.sh."""
import argparse
import os
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import tempfile
import subprocess
import sys
import mesh
from replay import subset
from columns import Plan

HERE=Path(__file__).resolve().parent
PROFILES={"auto","full","focus","spokes","wedge","near","thin","blend","trim","low"}

def parse_test(x):
    fields=x.split(":")
    if len(fields)==1: fields.append("full")
    if not (len(fields) in (2,3) and fields[1].split("@")[0] in PROFILES and fields[0] in {"4","6","8","10","12"}):
        raise argparse.ArgumentTypeError("Use e.g. 6:trim, 8:full, or 8:full:angle")
    profile=fields[1].split("@")
    if len(profile)>1 and (len(profile)!=2 or profile[0]=='auto' or not profile[1].isdigit() or not 1<=int(profile[1])<=22):
        raise argparse.ArgumentTypeError("A root suffix is @1 through @22 on an explicit profile")
    angular=len(fields)==3
    if angular and (int(fields[0])>8 or fields[2]!="angle"):
        raise argparse.ArgumentTypeError("Angle verification requires degree 4, 6 or 8")
    return int(fields[0]),fields[1],angular

def run_subproc(args,env,cwd,log,cap):
    # No preexec_fn, so this is safe even if several workers run together.
    prog="""import os,sys,resource
limit=int(sys.argv[1])*(1<<20)
resource.setrlimit(resource.RLIMIT_AS,(limit,limit))
os.execv(sys.executable,[sys.executable,'-B','-u',*sys.argv[2:]])"""
    job=[sys.executable,'-B','-c',prog,str(cap),*map(str,args)]
    return subprocess.run(job,env=env,cwd=cwd,stdout=log,stderr=subprocess.STDOUT).returncode

def solve(row,opts):
    final=opts.proofs/f'{row}.xz'
    env=dict(os.environ,OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',MKL_NUM_THREADS='1',
             RAYON_NUM_THREADS='1',ROW=str(row),DF='4',STYLE='0',TAG='solve',
             SNAPSHOT='0',RESUME='0')
    plan=Plan(row)
    prefix=f'{row} aut={len(plan.group)}'
    logpath=opts.logs/f'{row}.log'
    with logpath.open('a') as log:
        if final.exists():
            if run_subproc([HERE/'check.py',final,row],env,HERE,log,opts.cap):
                raise RuntimeError(f"Existing certificate failed at row {row}")
            return f'{prefix} verified existing'
        for degree,profile,angle in opts.test:
            if profile=='auto':
                profile,size=plan.choose(degree,opts.core_limit,angle)
                if profile is None:
                    print("skipped over-sized core",size,file=log,flush=True)
                    continue
            else:
                size=plan.estimate(degree,profile,angle)
            print("estimated shared columns",size,file=log,flush=True)
            env.update(D=str(degree),PROFILE=profile,ANGLE=str(int(angle)))
            label=f'{degree}:{profile}'+(':angle' if angle else '')
            print('trial',label,file=log,flush=True)
            with tempfile.TemporaryDirectory(dir=opts.proofs) as wd:
                scratch=Path(wd)
                for lib in ('nt.so','jac.so'):(scratch/lib).symlink_to(HERE/lib)
                rc=run_subproc([HERE/'launch.py'],env,wd,log,opts.cap)
                if rc:
                    print('proposal exit',rc,file=log,flush=True)
                    continue
                candidate=scratch/'trial.xz'
                if run_subproc([HERE/'pack.py','solve',row,degree,opts.bits,0,candidate],env,wd,log,opts.cap):
                    print('packing error',file=log,flush=True)
                    continue
                if run_subproc([HERE/'check.py',candidate,row],env,wd,log,opts.cap):
                    print('verification failed',file=log,flush=True)
                    continue
                candidate.replace(final)
                return f'{prefix} proved {label} {final.stat().st_size} bytes'
    return f'{prefix} unresolved, see {logpath}'

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    source=parser.add_mutually_exclusive_group(required=True)
    source.add_argument('--rows',type=int,nargs='+')
    source.add_argument('--input',type=Path,help='zero-based index list or .g6 subset')
    parser.add_argument('--test',type=parse_test,nargs='+',default=[parse_test('4:auto'),parse_test('6:auto')])
    parser.add_argument('--proofs',type=Path,default=HERE/'proofs')
    parser.add_argument('--logs',type=Path,default=HERE/'logs')
    parser.add_argument('--core-limit',type=int,default=14000,help='Shared-column budget for auto profiles')
    parser.add_argument('--bits',type=int,default=32)
    parser.add_argument('--jobs',type=int,default=1)
    parser.add_argument('--cap',type=int,default=4096,help='MiB address-space cap per worker')
    opts=parser.parse_args()
    ids=opts.rows or subset(opts.input)
    if not (len(set(ids))==len(ids) and all(0<=i<16060 for i in ids)):
        parser.error('Invalid or repeated row ID')
    if not opts.jobs>0 or not 1<=opts.bits<=52 or not opts.cap>=256 or opts.core_limit<=0:
        parser.error('Invalid worker count, bit count or resource cap')
    if not all((HERE/p).is_file() for p in ('nt.so','jac.so')):
        parser.error('Build the discovery kernels first using bash build.sh')
    opts.proofs=opts.proofs.resolve()
    opts.logs=opts.logs.resolve()
    opts.proofs.mkdir(parents=True,exist_ok=True)
    opts.logs.mkdir(parents=True,exist_ok=True)
    with ThreadPoolExecutor(max_workers=opts.jobs) as pool:
        for report in pool.map(lambda r:solve(r,opts),ids):
            print(report,flush=True)
if __name__=="__main__":main()
