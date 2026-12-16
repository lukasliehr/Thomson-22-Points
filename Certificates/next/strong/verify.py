"""Reconstruct domains directly from graph6 and verify a forest of closed-box cuts."""
from pathlib import Path
import argparse, hashlib, lzma, os, subprocess, tempfile, importlib.util
from vcore import reconstruct, Verifier, U, NBYTES

if not __debug__:
    raise RuntimeError("Enable assertions")
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
DIGEST = "c6611a956fd2317717178ae24e7ed34aa2973c47f150de17b3169300e07e18f1"
def take(f,n):
    b=f.read(n)
    if len(b)!=n: raise ValueError('Incomplete witness')
    return b

def verify(src,forest,v):
    assert hashlib.sha256(src).hexdigest()==DIGEST
    cases=src.splitlines(keepends=True)
    assert len(cases)==62 and all(len(row)==41 and row.endswith(b"\n") for row in cases)
    rows=[]; total=0; raw=0; least=None
    with lzma.open(forest,"rb") as f:
        for i,row in enumerate(cases):
            tag=take(f,1)
            if tag==b'0':
                rows.append(row)
                continue
            assert tag==b'1'
            z,ff,cuts=reconstruct(row[:-1])
            count=0
            def visit():
                nonlocal count,least
                e=take(f,1)[0]
                if e==255:
                    b=take(f,NBYTES)
                    n=v.check(z,ff,cuts,b)
                    assert n*U.denominator>U.numerator*(1<<42),(i,count,n)
                    count+=1
                    least=n if least is None else min(least,n)
                    return
                assert e<231
                k=take(f,1)[0]
                a,h=map(int,cuts[e])
                assert a<k<h
                cuts[e,1]=k
                visit()
                cuts[e]=[k,h]
                visit()
                cuts[e]=[a,h]
            visit()
            assert count>=1
            total+=count
            raw+=(count==1)
            print("Row",i,"leaves",count,flush=True)
        assert f.read(1)==b''
    print("PASS",62-len(rows),"graphs,",raw,"without cuts,",total,"leaves; least bound",least,"/ 2^42")
    return b"".join(rows)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record',action='store_true',help='write the exact open stream for the bundled witnesses')
    parser.add_argument('--additional',type=Path,help='check additional files from a search verified/ directory')
    parser.add_argument('--out',type=Path,help='write an extended open stream here')
    args=parser.parse_args()
    assert not (args.additional and args.record)
    assert not (args.out and args.out.resolve()==(HERE/'open.g6').resolve())
    source=(ROOT/'endgame/strong.g6').read_bytes()
    with tempfile.TemporaryDirectory() as work:
        lib=Path(work)/'check.so'
        subprocess.run([os.environ.get('CXX','g++'),'-std=c++20','-O3','-march=native','-fPIC','-shared',str(HERE/'facecheck.cpp'),'-o',str(lib)],check=True)
        rest=verify(source,HERE/'angles.xz',Verifier(str(lib)))
    high=sorted(HERE.glob('case-*.xz'))+sorted(HERE.glob('support-*.xz'))
    if args.additional:
        assert args.additional.is_dir()
        high.extend(sorted(args.additional.glob('case-*.xz')))
        high.extend(sorted(args.additional.glob('support-*.xz')))
    if high:
        spec=importlib.util.spec_from_file_location('ordinary',ROOT/'endgame/verify.py')
        ck=importlib.util.module_from_spec(spec);spec.loader.exec_module(ck)
        rows=rest.splitlines(keepends=True)
        for path in high:
            index=int(path.stem.split('-')[1])
            assert 0<=index<62
            row=source.splitlines(keepends=True)[index]
            assert row in rows
            if path.name.startswith('case-'):
                ck.verify(row,path)
            else:
                import angle_sos
                angle_sos.check(row,path,ck)
            rows.remove(row)
        rest=b''.join(rows)
    if args.record:(HERE/'open.g6').write_bytes(rest)
    elif not args.additional:assert rest==(HERE/'open.g6').read_bytes()
    if args.out:args.out.write_bytes(rest)
    print('Remaining complete graphs',len(rest)//41,hashlib.sha256(rest).hexdigest())
if __name__=='__main__':main()
