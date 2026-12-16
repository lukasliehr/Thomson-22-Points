"""Numerical proposal only. The exact replay is a separate process."""
from pathlib import Path
import os
import runpy
import sys
import numpy as np
from core import NT
import full
import polish
from condition import Split

ROOT = Path(__file__).resolve().parents[1]
# Use the existing driver and exporter with the joint patch builder.
full.Full = Split
tag = os.environ['TAG']
row = os.environ['ROW']


def repair():
    """Polish an iterate even if its numerical bound did not cross the target."""
    B = Split(int(os.environ['D']), 10)
    B.build()
    f = B.numerical()
    h = NT(f)
    z = np.load(tag + '.npy')
    z = polish.improve(f, h, z, 2, 1.e-14)
    print('polished estimate', f.f0-z@f.b-np.sum(abs(f.c-f.A.T@z)))
    np.save(tag + '.pol.npy', z)


if os.getenv('REUSE') != '1':
    try:
        runpy.run_path(str(ROOT / 'third/fhl.py'))
    except SystemExit as exc:
        if exc.code != 3 or os.getenv('FLOOR') != '1':
            raise
        repair()
elif not Path(tag + '.pol.npy').exists():
    repair()
sys.argv[1:] = [os.getenv('BITS', '25'), f'{row}.xz']
runpy.run_path(str(ROOT / 'third/pack4.py'))
