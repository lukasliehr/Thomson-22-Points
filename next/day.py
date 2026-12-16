"""Plan or run a time-bounded search for new certificates on the OPEN streams.
No pass reads a numerical result as a mathematical exclusion.
"""
from pathlib import Path
import argparse,sys,os,time,math,subprocess,signal,shutil
from concurrent.futures import ThreadPoolExecutor
from collections import Counter
if not __debug__:raise RuntimeError('Assertions required')
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
sys.path.insert(0,str(HERE/'hybrid'))
from columns import Plan
PARSER=argparse.ArgumentParser(description=__doc__)
PARSER.add_argument('--run',action='store_true',help='Actually launch searches. Default prints a plan.')
PARSER.add_argument('--out',type=Path,default=ROOT/'trial-day')
PARSER.add_argument('--hours',type=float,default=20,help='Wall limit for new proposal attempts, before their final independent replay')
PARSER.add_argument('--jobs',type=int,default=10,help='Parallel one-thread weak solvers')
PARSER.add_argument('--cap',type=int,default=6400,help='MiB address-space cap per weak worker')
PARSER.add_argument('--limit',type=int,default=12500,help='Shared-column ceiling for the initial degree-six pass')
PARSER.add_argument('--weak-only',action='store_true')
PARSER.add_argument('--passes',type=int,choices=(1,2,3),default=3,help='Number of weak proposal passes')
PARSER.add_argument('--case1',type=Path,help='Use a separate first-orbit search output. A missing or failing file leaves 10157 open.')
PARSER.add_argument('--take',type=int,help='Restrict the weak test to the first K scheduled rows')
PARSER.add_argument('--source',type=Path,default=HERE/'weak.txt',help='Weak row list or an explicit test subset of the original stream')
PARSER.add_argument('--tsv',type=Path,help='Write the per-mesh numerical estimates')
opts=PARSER.parse_args()
assert 0<opts.hours<=24 and 1<=opts.jobs<=64 and opts.cap>256 and 3000<=opts.limit<=40000
assert opts.take is None or opts.take>0
OUT=opts.out.resolve()
env=dict(os.environ,OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',PYTHONDONTWRITEBYTECODE='1',LC_ALL='C')
def schedule():
    ids=list(map(int,opts.source.read_text().split()))
    assert ids==sorted(set(ids)) and all(i in range(16060) for i in ids)
    plan=[]
    for row in ids:
        p=Plan(row)
        # Prioritize the features that succeeded on 1556, 6676 and 15603.
        profile=None
        if len(p.group)>=3:
            n=p.estimate(8,'blend')
            if n<=opts.limit+1500:profile='8:blend'
        if profile is None:
            for k in range(len(p.vertices),0,-1):
                name='focus' if k==len(p.vertices) else f'focus@{k}'
                n=p.estimate(6,name)
                if n<=opts.limit:
                    profile='6:'+name;break
        if profile is None:
            name,n=p.choose(6,opts.limit)
            if name is None:raise ValueError('core limit is too low')
            profile='6:'+name
        # A sizing estimate, not an upper bound or prediction of success.
        forecast=math.ceil(55*(1+(n/5000)**3)+(560 if profile.startswith('8:') else 170)/len(p.group)+55)
        if row==10157:profile,n,forecast='orbit-1-D12',15623,3600
        plan.append((row,len(p.group),profile,n,forecast))
    plan.sort(key=lambda t:(-t[1],t[4],t[0]))
    if opts.take:plan=plan[:opts.take]
    cores=sum(t[-1] for t in plan);workers=[0]*opts.jobs
    for t in plan:
        if t[0]==10157:continue
        j=workers.index(min(workers));workers[j]+=t[-1]
    print('Weak plans',len(plan),'by automorphism count',dict(Counter(t[1] for t in plan)))
    print('Initial profiles',dict(Counter(t[2] for t in plan)))
    print('Model for first proposals only, assuming one full core per worker')
    print('CPU seconds',cores,'worker count',opts.jobs,'estimated wall hours',round(max(max(workers)/3600,int(any(t[0]==10157 for t in plan))),2))
    print('Approximately',round(opts.cap*opts.jobs/1024,2),'GiB total address cap for weak worker children.')
    print('Reserve additional space for the OS, file cache and a separate strong worker.')
    if opts.tsv:
        opts.tsv.write_text('row\tautomorphisms\tprofile\tshared_columns\testimated_cpu_s\n'+''.join('\t'.join(map(str,t))+'\n' for t in plan))
    return plan
def run():
    work=schedule()
    if not opts.run:return
    OUT.mkdir(exist_ok=True,parents=True)
    (OUT/'logs').mkdir(exist_ok=True)
    (OUT/'weak').mkdir(exist_ok=True)
    (OUT/'strong/verified').mkdir(exist_ok=True,parents=True)
    if not opts.weak_only:
        for q in (HERE/'strong/additional').glob('*'):
            if q.suffix in ('.xz','.json','.force'):
                v=OUT/'strong/verified'/q.name
                if v.exists() and v.read_bytes()!=q.read_bytes():
                    raise RuntimeError('Conflicting strong certificates, choose a fresh output directory')
                if not v.exists():shutil.copyfile(q,v)
    ids=sorted(t[0] for t in work)
    (OUT/'input.txt').write_text(''.join(f'{i}\n' for i in ids))
    start=time.monotonic();end=start+opts.hours*3600
    py=[sys.executable,'-B']
    def call(args):
        subprocess.run(args,cwd=ROOT,env=env,check=True)
    def attempt(args,label,when):
        left=when-time.monotonic()
        if left<=0:return None
        with (OUT/'logs'/(label+'.txt')).open('a') as log:
            # One process group for this attempt only.
            p=subprocess.Popen(args,cwd=ROOT,env=env,start_new_session=True,stdout=log,stderr=subprocess.STDOUT)
            try:rc=p.wait(timeout=left)
            except subprocess.TimeoutExpired:
                try:os.killpg(p.pid,signal.SIGTERM)
                except ProcessLookupError:pass
                try:p.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    try:os.killpg(p.pid,signal.SIGKILL)
                    except ProcessLookupError:pass
                    p.wait()
                rc='time limit'
            print(label,'exit',rc,'elapsed',round(time.monotonic()-start,1),flush=True)
            return rc
    call(['bash','next/hybrid/build.sh'])
    def strong():
        for i in map(int,(HERE/('current-strong.txt' if (HERE/'current-strong.txt').exists() else 'strong.txt')).read_text().split()):
            if time.monotonic()>=end:return
            if any((OUT/'strong/verified').glob(f'*-{i}.xz')):continue
            args=py+['next/strong/search/run.py',str(i),'--out',str(OUT/'strong'),'--packed','--memory-gib','14','--degree','6','--zonal','14','--far-order','2','--fit','1','--forces']
            attempt(args,'strong-'+str(i),end)
    def reference():
        case=OUT/'reference'
        if opts.case1 is None and not (case/'case1.xz').exists():
            args=['bash','next/candidate/search/run.sh','1','12',str(case)]
            attempt(['env','STABILIZE=1',*args],'reference',end)
    def weak(job):
        (i,aut,profile,n,cpu),stage=job
        if time.monotonic()>=end or (OUT/'weak'/f'{i}.xz').exists():return
        if stage==0:tests=[profile]
        elif stage==1:tests=['6:auto:angle'] if aut<=2 else ['8:auto:angle']
        else:tests=['8:auto'] if aut<=2 else ['10:auto']
        args=py+['next/hybrid/solve.py','--rows',str(i),'--proofs',str(OUT/'weak'),'--logs',str(OUT/'logs'),'--jobs','1','--cap',str(opts.cap),'--core-limit',str(opts.limit+1500*stage),'--test',*tests]
        attempt(args,f'weak-{i}-{stage}',end)
    with ThreadPoolExecutor(2) as strongpool,ThreadPoolExecutor(opts.jobs) as workers:
        a=None if opts.weak_only else strongpool.submit(strong)
        ref=strongpool.submit(reference) if 10157 in ids else None
        for stage in range(opts.passes):
            if time.monotonic()>=end:break
            list(workers.map(weak,[(w,stage) for w in work if w[0]!=10157]))
        if a:a.result()
        if ref:ref.result()
    print('Starting independent acceptance tests',flush=True)
    if not opts.weak_only:call(py+['next/strong/verify.py','--additional',str(OUT/'strong/verified'),'--out',str(OUT/'strong.g6')])
    source=OUT/'input.txt'
    if 10157 in ids:
        cert=opts.case1.resolve() if opts.case1 else OUT/'reference/case1.xz'
        if cert.is_file():
            rc=subprocess.run(py+['next/reference.py',str(cert)],cwd=ROOT,env=env).returncode
            if rc==0:
                source=OUT/'after-reference.txt'
                source.write_text(''.join(f'{i}\n' for i in ids if i!=10157))
            else:print('Reference check failed. Keeping 10157.')
        else:print('Reference file unavailable. Keeping 10157.')
    call(py+['next/hybrid/replay.py','--input',str(source),'--proofs',str(OUT/'weak'),'--out',str(OUT/'remaining'),'--jobs',str(min(opts.jobs,4))])
    print('Snapshot scope',len(ids),'weak inputs. See remaining.g6 and, for a combined run, strong.g6.')
if __name__=='__main__':run()
