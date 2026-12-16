"""Combine complete trees from optional retries after the first product-cut search.
The proof reader visits every tree again with all root restrictions removed.
"""
import sys
from pathlib import Path
import lzma,struct,os
C=Path(__file__).resolve().parents[1]/'cells'
os.chdir(C)
sys.path.insert(0,str(C))
sys.argv=['collect.py','--slices','--store']
import direct
if not __debug__:raise RuntimeError('Assertions required')
ids=list(map(int,Path('weak.txt').read_text().split()))
with lzma.open('slices.xz','wb',preset=3) as out:
    for i in ids:
        choices=[q for folder in ('probe','batch','more') if (q:=Path('../slices')/folder/f'{i}.bin').exists()]
        if choices:
            data=min([q.read_bytes() for q in choices],key=len)
            out.write(struct.pack('<H',i)+data)
direct.check()
