"""Consume complete blocks of the first-pass residual witnesses."""
from second import *
import os
def active(i):
    return not Path('angle/left.txt').is_file() and len(Path(f'angle/runs/{i}.log').read_text().splitlines())<len(range(i,5726,8))
def select():
    ready=[];wait=False
    for i in range(8):
        actual=active(i)
        wait |= actual
        p=Path(f'angle/runs/{i}.miss')
        n=p.stat().st_size//(4+8*(NF+NP))
        if actual and not Path('angle/left.txt').is_file():
            n=n//20*20
        for start in range(0,n,20):
            base=f'second/p{i}-{start:04}'
            if Path(base).exists():continue
            ready.append((start,i,base,n))
    for start,i,base,n in sorted(ready):
        try:
            with open(base,'x') as q:
                p=Path(f'angle/runs/{i}.miss')
                r=np.dtype([('i','<u4'),('x','<f8',(NF+NP,))])
                x=np.fromfile(p,dtype=r,count=min(20,n-start),offset=start*r.itemsize)
                assert len(x)==min(20,n-start)
                d={int(t['i']):t['x'] for t in x}
                q.write(''.join(f'{k}\n' for k in d))
        except FileExistsError:continue
        return d,base
    return None,wait
if __name__=='__main__':
    import contextlib
    while True:
        d,b=select()
        if d is not None:
            print(b,len(d),flush=True)
            with open(b+'.log','w') as f,contextlib.redirect_stdout(f):
                run(list(d),d,steps=780,verify_refine=245,path=b+'.ok')
        elif not b:break
        else:time.sleep(2)
