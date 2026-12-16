"""Lossless or rounded compression followed by mandatory independent replay."""
from pathlib import Path
import tempfile,lzma,json,sys
import verify4
def shorten(p,out,bits):
    row=int(p.stem)
    w=json.loads(lzma.decompress(p.read_bytes()))
    shift=w['bits']-bits
    assert shift>=0
    if shift:
        for i,F in enumerate(w['factors']):
            if F:
                seq=[[((v+(1<<(shift-1)))>>shift) for v in col] for col in zip(*F,strict=True)]
                keep=list(zip(*(a for a in seq if any(a))))
                w['factors'][i]=keep
        w['bits']=bits
    data=lzma.compress(json.dumps(w,separators=(',',':')).encode(),preset=5)
    with tempfile.TemporaryDirectory() as td:
        tmp=Path(td)/p.name
        tmp.write_bytes(data)
        verify4.verify(tmp,row)
        out.write_bytes(data)
    print(row,len(data),flush=True)
if __name__=='__main__':
    verify4.cut()
    shorten(Path(sys.argv[1]),Path(sys.argv[2]),int(sys.argv[3]))
