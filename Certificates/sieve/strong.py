"""One-box labelled degree-seven Legendre comparison, valid when every edge is strong."""
from z22 import calc
from pathlib import Path
import sys
src,dst=sys.argv[1:3]
lines=Path(src).read_text().splitlines()
res=calc(src,[475,795,470,115,435],sys.argv[3] if len(sys.argv)>3 else 'make')
Path(dst).write_text(''.join(lines[i]+'\n' for i,*_ in res))
