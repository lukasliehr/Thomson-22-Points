"""Small adversarial tests of the new certificate boundary. Run with assertions."""
import lzma
from collections import defaultdict
from pathlib import Path
from tempfile import TemporaryDirectory
import restricted
from restricted import masks, ROOT
from transport import decode, encode

if not __debug__:
    raise RuntimeError('Assertions required')


def reject(label, f):
    try:
        f()
    except AssertionError:
        print('PASS rejected',label)
        return
    raise AssertionError('Accepted '+label)


def main():
    first = ROOT/'equilibrium/proofs/12279a.qx'
    second = ROOT/'equilibrium/proofs/12279b.qx'
    floor = ROOT/'continuation/limited/264.qx'
    reject('out-of-order contact proof',lambda:masks.verify(second,defaultdict(set)))
    reject('energy floor missing required contacts',lambda:restricted.evaluate(floor,defaultdict(set)))
    raw = lzma.decompress(first.read_bytes())
    reject('damaged factor payload',lambda:decode(raw[:8]+bytes([raw[8]^1])+raw[9:]))
    with TemporaryDirectory() as d:
        path=Path(d)/'trial.qx'
        w=decode(raw)
        for key,bad in [('price',-1),('min',0),('set',[0,0])]:
            changed=dict(w,condition={**w['condition'],key:bad})
            path.write_bytes(lzma.compress(encode(changed),preset=0))
            reject('invalid count '+key,lambda:masks.verify(path,defaultdict(set)))
        altered=dict(w,condition={**w['condition'],'price':0})
        path.write_bytes(lzma.compress(encode(altered),preset=0))
        masks.verify4.cut()
        reject('zeroed price with recomputed digest',lambda:masks.verify(path,defaultdict(set)))


if __name__=='__main__':
    main()
