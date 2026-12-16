"""Subtract exactly verified rows from any subset of families/weak-open.g6."""
from pathlib import Path
import argparse,hashlib
import check,cut,mesh
if not __debug__:raise RuntimeError('Enable assertions')
HERE=Path(__file__).resolve().parent

def subset(path):
    if path is None:return list(range(16060))
    if path.suffix=='.g6':
        raw=mesh.original()
        lut={raw[i*41:i*41+41]:i for i in range(16060)}
        assert len(lut)==16060
        z=path.read_bytes()
        assert len(z)%41==0
        ids=[lut[z[i:i+41]] for i in range(0,len(z),41)]
    else:
        ids=list(map(int,path.read_text().split()))
    assert len(set(ids))==len(ids) and all(0<=i<16060 for i in ids)
    return ids

def verify_one(item):
    from io import StringIO
    from contextlib import redirect_stdout
    path,row=item
    buffer=StringIO()
    with redirect_stdout(buffer):
        check.verify(path,row)
    return buffer.getvalue()

def main():
    arg=argparse.ArgumentParser(description=__doc__)
    arg.add_argument('--input',type=Path,help='zero-based row list or .g6 subset in desired order')
    arg.add_argument('--proofs',type=Path,default=HERE/'proofs')
    arg.add_argument('--out',type=Path,help='prefix for output .txt and .g6 files')
    arg.add_argument('--require-all',action='store_true',help='fail on a missing certificate')
    arg.add_argument('--jobs',type=int,default=1,help='Independent single-threaded checker processes')
    opts=arg.parse_args();cut.verify();src=mesh.original();ids=subset(opts.input)
    assert opts.jobs>0
    hit=[];left=[]
    for row in ids:
        path=opts.proofs/f'{row}.xz'
        if path.exists():
            hit.append((path,row))
        elif opts.require_all:raise FileNotFoundError(path)
        else:left.append(row)
    if opts.jobs==1:
        for entry in hit:
            print(verify_one(entry),end="",flush=True)
    else:
        from concurrent.futures import ProcessPoolExecutor
        with ProcessPoolExecutor(max_workers=opts.jobs) as pool:
            for log in pool.map(verify_one,hit):
                print(log,end="",flush=True)
    print("checked",len(hit),"left",len(left),"input",len(ids))
    print("IDs proved",*(r for p,r in hit))
    rem=b''.join(src[41*r:41*(r+1)] for r in left)
    if opts.out:
        files=[opts.out.with_suffix('.txt'),opts.out.with_suffix('.g6')]
        for p in files:
            assert p.resolve()!=mesh.SOURCE.resolve()
            if opts.input: assert p.resolve()!=opts.input.resolve()
        files[0].write_text(''.join(f'{r}\n' for r in left))
        files[1].write_bytes(rem)
    print("output SHA256",hashlib.sha256(rem).hexdigest())
if __name__=='__main__':main()
