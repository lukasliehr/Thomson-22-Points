"""Small regression tests. Run after the ordinary arithmetic replay."""
from contextlib import redirect_stdout
import io
import lzma
from pathlib import Path
import tempfile
from cover import HERE, source, cover
from verify import Q, c, f, evaluate, setup
from transport import decode, encode

if not __debug__:raise RuntimeError('Assertions required')
def require_rejection(test):
    try:
        test()
    except AssertionError:
        return
    raise AssertionError('Invalid data accepted')

def run():
    W=source()[0]
    # Exercise coverage in isolation with artificially passing scores.
    # These coefficients are never used as evidence in the proof.
    boxes=[]
    for p in sorted((HERE/'proofs').glob('*.qx')):
        w=decode(lzma.decompress(p.read_bytes()))
        weak,ranges,g=setup(w)
        boxes.append((p.name,weak,ranges,g,c.upper+1))
    with redirect_stdout(io.StringIO()):
        cover(W,boxes)
        for k in range(len(boxes)):
            require_rejection(lambda:cover(W,boxes[:k]+boxes[k+1:]))
        hi=next(t[2] for t in boxes if t[0]=='hi.qx')
        for e in hi:hi[e]=(Q(561,1000),hi[e][1])
        require_rejection(lambda:cover(W,boxes))
    print('PASS removing any one of the eight witnesses leaves a gap. A cut moved by .001 is rejected.')
    f.cut()
    w=decode(lzma.decompress((HERE/'proofs/hi.qx').read_bytes()))
    require_rejection(lambda:setup(dict(w,weak=[[3,11]])))
    require_rejection(lambda:setup(dict(w,cuts=w['cuts']*2)))
    with tempfile.TemporaryDirectory() as d:
        path=Path(d)/'invalid.qx'
        w['factors']=[[[0]]]+[[] for _ in w['factors'][1:]]
        path.write_bytes(lzma.compress(encode(w)))
        with redirect_stdout(io.StringIO()):
            assert evaluate(path)[-1]<=c.upper
        w['factors'].append([])
        path.write_bytes(lzma.compress(encode(w)))
        require_rejection(lambda:evaluate(path))
    print('PASS wrong marking, duplicate cut, zero factors and surplus block rejected.')

if __name__=='__main__':run()
