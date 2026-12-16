"""Verify every available strict lower bound on the 160 residual weak meshes."""
from collections import Counter
import argparse
import hashlib
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / 'engine'))
import check
import cut
import mesh
import price


def records(ids):
    raw = mesh.original()
    return b''.join(raw[41*i:41*(i+1)] for i in ids)


def inputs():
    # Keep a snapshot so the replay also works on the isolated compute host.
    files = []
    for ext, digest in (
        ('txt', 'ab7c0a2edc7b022cfd45cfeb5a86de301237bf7ee39f3840f3b17cc26637bcc2'),
        ('g6', '6c2816fe4d837143be0e47747f7d1d7cf3a295c6c5fad96a69cdcef3fe676c69')
    ):
        f = HERE / ('weak.' + ext)
        data = f.read_bytes()
        assert hashlib.sha256(data).hexdigest() == digest
        master = HERE.parents[1] / 'next' / f.name
        if master.exists():
            assert master.read_bytes() == data
        files.append(data)
    ids = list(map(int, files[0].split()))
    assert len(set(ids)) == len(ids) == 160
    assert all(0 <= i < 16060 for i in ids)
    assert records(ids) == files[1]
    return ids


def profile(ids):
    return dict(sorted(Counter(sum(sum(row)==4 for row in mesh.graph(i))
                               for i in ids).items()))


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument('--record', action='store_true',
                     help='create the included and left lists after successful checks')
    arg.add_argument('--proofs', type=Path, default=HERE / 'proofs')
    opts = arg.parse_args()
    ids = inputs()
    print("input", len(ids), "by number of degree-four vertices", profile(ids))
    cut.verify()
    price.validate()
    print("PASS six signed conditional angle bounds", flush=True)
    found = {p.name for p in opts.proofs.glob('*.xz')}
    rows = [i for i in ids if f'{i}.xz' in found]
    assert len(rows) == len(found) > 0
    left = [i for i in ids if i not in rows]
    for i in rows:
        path = opts.proofs / f'{i}.xz'
        check.verify(path, i)
        print("degree-four count", sum(sum(r)==4 for r in check.A), flush=True)
    rem = records(left)
    from shape import compare
    compare(ids, left)
    outputs = {
        'included.txt': ''.join(f'{i}\n' for i in rows).encode(),
        'left.txt': ''.join(f'{i}\n' for i in left).encode(),
        'left.g6': rem
    }
    for name, data in outputs.items():
        path = HERE / name
        if opts.record:
            path.write_bytes(data)
        assert path.read_bytes() == data
    print("proved", *rows)
    print("left", len(left), "by number of degree-four vertices", profile(left))
    print("SHA256 left.g6", hashlib.sha256(rem).hexdigest())


if __name__ == '__main__':
    main()
