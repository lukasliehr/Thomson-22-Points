"""Verify the comparison covering all remaining weak sets on row 455."""
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Enable Python assertions")
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT/'continuation'))
from continuation import replay as old
from restricted import c, evaluate, data

ROW = 455


def original():
    """Prove the old contact hypotheses directly from the original mesh."""
    old.verify4.cut()
    files = [('mask', str(p.relative_to(ROOT)))
             for p in sorted((ROOT/'equilibrium/proofs').glob('455*.qx'))]
    files += [('rule', str(p.relative_to(ROOT)))
              for p in sorted((ROOT/'continuation/rules').glob('455-strong*.qx'))]
    _, log, _, strong, excluded, _, _, _ = old.run((ROW, files, set()))
    print(log, end='', flush=True)
    assert len(strong) == 40 and not excluded
    return dict(strong=strong)


def verify(record):
    """Use a verified row-455 record from continuation.replay or original()."""
    old.verify4.cut()
    c.check_graph(ROW)
    strong = set(map(tuple, record['strong']))
    known = {ROW: {c.rep(e) for e in strong}}
    assert strong == {e for e in c.edges if c.rep(e) in known[ROW]}
    path = HERE/'455.qx'
    w = data(path)
    assert w['row'] == ROW and w['D'] == 10 and w['cut'] is None
    i, bound, cut = evaluate(path, known)
    assert i == ROW and cut is None and bound > c.upper
    print('PASS row 455, all weak sets, floor', old.fmt(bound), flush=True)
    return bound


if __name__ == '__main__':
    verify(original())
