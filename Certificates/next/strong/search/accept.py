"""Reopen an exported proposal with the arithmetic checker in a new interpreter."""
from pathlib import Path
import importlib.util
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")
here=Path(__file__).resolve().parents[1]
root=here.parents[1]
sys.path.insert(0,str(here))
spec=importlib.util.spec_from_file_location('ordinary',root/'endgame/verify.py')
ck=importlib.util.module_from_spec(spec)
spec.loader.exec_module(ck)
index=int(sys.argv[1])
path=Path(sys.argv[2])
row=(root/'endgame/strong.g6').read_bytes().splitlines(keepends=True)[index]
if path.name.startswith('case-'):
    ck.verify(row,path)
else:
    import angle_sos
    angle_sos.check(row,path,ck)
print('CERTIFIED row',index)
