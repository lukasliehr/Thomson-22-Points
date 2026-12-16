"""Re-encode a dyadic witness at lower precision, then check every inequality."""
import argparse,json,lzma
from pathlib import Path
import tempfile
import check,cut

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source',type=Path)
    parser.add_argument('dest',type=Path)
    parser.add_argument('row',type=int)
    parser.add_argument('bits',type=int)
    args=parser.parse_args()
    cut.verify()
    with lzma.open(args.source,'rt') as f:w=json.load(f)
    shift=w['bits']-args.bits
    assert 0<shift<=54
    w['bits']=args.bits
    for i,block in enumerate(w['factors']):
        if not block:continue
        cols=[[((x+(1<<(shift-1)))>>shift) for x in c] for c in zip(*block,strict=True)]
        w['factors'][i]=list(map(list,zip(*(c for c in cols if any(c)))))
    args.dest.parent.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory(dir=args.dest.parent) as td:
        out=Path(td)/'rounded.xz'
        with lzma.open(out,'wt',preset=6) as f:json.dump(w,f,separators=(',',':'))
        check.verify(out,args.row)
        print(args.source.stat().st_size,"to",out.stat().st_size,"bytes")
        out.replace(args.dest)
if __name__=="__main__":main()
