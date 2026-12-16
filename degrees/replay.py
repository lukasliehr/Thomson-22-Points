"""Finite exact checks for the 22-point degree and count reduction.

Assumes stationarity, energy at most 185.287536150 and pair
products at most .795. Graph-specific conclusions need the additional
geometric hypotheses in README.md.
"""
from pathlib import Path
import sys
from counts.verify import Face, Q
from valence.check_degree import Valence

if not __debug__:
    raise RuntimeError("Enable assertions")
HERE = Path(__file__).resolve().parent
CERT = HERE / "certs"
CAP = Q(159, 200)


def degree(exe, name, a, d, link=None):
    v = Valence(CERT / (name + ".json"))
    assert (v.n, v.d, v.a, v.b, v.eq) == (22, d, a, CAP, int(link is not None))
    if link is None:
        assert not v.link and d in (3, 8)
    else:
        assert d == 7 and v.link and v.max_tri == link
    v.prove(exe)


def count(exe, name, a, losses, local=False):
    v = Face(CERT / (name + ".json"))
    assert v.n == 22 and v.box == [(Q(-1), a), (a, CAP)]
    if local:
        assert v.dmax == 7
    else:
        assert not v.factors
    print("Checking", name, "threshold", a, "cap", CAP, "preloss units 1e-9", losses, flush=True)
    ineq = v.checked(exe, [Q(t, 10**9) for t in losses], weighted=True)
    print("Exact coefficients m,H,V,rhs", ineq, flush=True)
    return ineq


def h_test(exe, name, a, losses):
    cm, ch, cv, rhs = count(exe, name, a, losses)
    # From 4 <= d <= 7 we have 44 <= m <= 77, 0 <= V <= 22.
    assert ch < 0
    assert max(cm*m + ch + cv*v for m in (44, 77) for v in (0, 22)) < rhs
    print("PASS H <= 0 at", a, flush=True)


def verify_branch(exe, branch):
    if branch == '47':
        a = Q(47, 100)
        link = "d7t5"
        tests = [
            ("h47", [850, 1000, 1400, 1200]),
            ("m47", [1100, 1300, 1800, 1300]),
            ("wide5447", [365, 365, 510, 490]),
            ("v47", [600, 700, 1800, 1700]),
            ("v6047", [420, 450, 650, 690]),
        ]
        tops = [4, 5, 5, 5, 5, 4, 4]
    else:
        assert branch == '475'
        a = Q(19, 40)
        link = "d7t5475"
        tests = [
            ("h475", [690]*4),
            ("m475", [900, 1100, 1650, 1000]),
            ("widev475", [1120, 1200, 1700, 1500]),
            ("v60475", [380, 405, 650, 620]),
        ]
        tops = [5, 5, 5, 5, 5, 4, 4]
    h_test(exe, tests[0][0], a, tests[0][1])
    degree(exe, link, a, 7, 5)
    cuts = [count(exe, name, a, loss, local=name.startswith("wide")) for name, loss in tests[1:]]
    # Here we use H=0 and the plane graph bound m<=60.
    # The local cuts also use at most two common neighbors of a contact.
    survivors = {}
    for m in range(44, 61):
        for v in range(23):
            if any(cm*m + cv*v < rhs for cm, ch, cv, rhs in cuts):
                continue
            assert m >= 54 and v <= tops[m-54], (m, v)
            for n7 in range(v+1):
                n4 = v - n7
                n6 = 2*m - 110 + n4 - 2*n7
                n5 = 22 - n4 - n6 - n7
                if min(n5, n6) >= 0:
                    survivors.setdefault(m, []).append((n4, n5, n6, n7))
    assert (0, 12, 10, 0) in survivors[60]
    assert sorted(survivors) == list(range(54, 61))
    for m, opts in sorted(survivors.items()):
        print("m", m, "Vmax", max(x[0]+x[3] for x in opts), "n7max", max(x[3] for x in opts), "degree profiles", len(opts))
    print("PASS threshold", a, "under H=0, planarity and c_edge <= 2", flush=True)


if __name__ == "__main__":
    exe = Path(sys.argv[1]).resolve()
    branches = sys.argv[2:] or ["47", "475"]
    degree(exe, "d348", Q(12, 25), 3)
    degree(exe, "d845", Q(9, 20), 8)
    print("PASS degrees 4..7 for every threshold .45 through .48")
    h_test(exe, "h48", Q(12, 25), [400]*4)
    for branch in branches:
        verify_branch(exe, branch)
