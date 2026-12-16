"""Numerical proposal on the full product lift. Run pack_global.py for export."""
from pathlib import Path
import runpy
import json
from globalmom import *
from merges import Merge
import full
import cases
import state

ROOT = Path(__file__).resolve().parents[1]
known = json.loads((ROOT/'continuation/restrictions.json').read_text())[str(ROW)]
cases.ACTIVE.difference_update(rep(tuple(e)) for e in known['strong'])
assert state.PROFILE == 'spokes'
Global.hinge = Merge.hinge
full.Full = Global
if os.getenv('SPINS'):
    from spins import Spins
    assert ROW == 12279 and os.environ['SPINS'] == '123'
    cases.ACTIVE.difference_update({(0,2),(0,3)})
    full.Full = Spins
runpy.run_path(str(ROOT/'third/fhl.py'))
