"""Recheck both ordinary and marked inequalities at the same rational witnesses."""
import json
from fractions import Fraction as Q
import os
from multiprocessing import Pool
from pathlib import Path
import subprocess
import sys
import tempfile

import marked
import polynomial

if not __debug__:
    raise RuntimeError("Run Python without -O")


def filename(i):
    return f"one{i}.json"


def ordinary(job):
    i,work=job
    fn=filename(i)
    data=json.loads(Path(fn).read_text(),parse_float=Q)
    assert data["t"]==Q(i,1000) and data["theta"]==Q(19,40) and data["common"]==1
    poly=os.path.join(work,f"coefficients{i}")
    polynomial.run(fn,poly)
    with open(poly) as inp:
        subprocess.run([os.path.join(work,"verify")],stdin=inp,check=True)
    os.unlink(poly)
    print("Ordinary inequalities passed",fn,flush=True)


def anchored(job):
    i,j,designation,work=job
    files=filename(i)+","+filename(j)
    marked.run(files,marked.Q(i,1000),marked.Q(j,1000),designation,
               exe=os.path.join(work,"marked"))


def replay(workers):
    knots=(435,475,515)
    with tempfile.TemporaryDirectory() as work:
        for name in ("marked","verify"):
            path=os.path.join(work,name)
            subprocess.run([os.environ.get("CXX","g++"),"-std=c++20","-O3","-o",path,name+".cpp"],check=True)
        with Pool(workers) as pool:
            pool.map(ordinary,[(i,work) for i in knots],chunksize=1)
            pool.map(anchored,[(i,j,v,work) for i,j in zip(knots,knots[1:]) for v in (0,1)],chunksize=1)
    print("PASS one common neighbor excluded",knots[0],knots[-1],"over 1000")

if __name__=="__main__":
    replay(int(os.environ.get("N22_WORKERS","4")))
