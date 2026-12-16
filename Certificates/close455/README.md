# Excluding completed mesh 455

The [single certificate](455.qx) gives the rational lower bound

$$
 E\ \ge\ 185.2876854970609021\ >\ 185.28753615=U .
$$

This rules out all 4,361 marking orbits on mesh 455 in the
[four-mesh checkpoint](../continuation/README.md). Together with the
other exclusions at that checkpoint, it leaves just **262, 264, 12279**.
In particular, every vertex in a remaining completion has degree five
or six. Deleting inserted diagonals may still give a smaller contact degree.

## Proof

The vertex labelled 2 in the original row has completed degree four.
Minimum contact degree four forces all its spokes to be strong. The
[initial comparisons](../equilibrium/README.md) force 30 further contacts.
The [next three comparisons](../continuation/ledger.tsv) named
`455-strong`, `455-strong-plus-10` and `455-strong-plus-15` force ten more.
Use these 40 proved contacts simultaneously. This leaves 16 positions
eligible to be weak, in ten orbits under the verified two-element mesh
group. The two count restrictions on the wheel and the total number of
insertions from that checkpoint are unnecessary.

For any realization, uniformly relabel the points and their weak flags
together by a mesh automorphism. This preserves energy. The
[labelled comparison](../next/hybrid/README.md) bounds its expectation using
the degree-19 pair minorants, order-ten Legendre matrices and rooted tests
on mesh spokes. Use all triples through total degree ten, the
[conditional angle and incidence forms](../third/CONDITIONAL.md), the
[four-state edge decomposition](../third/FOUR.md) and the
[joint two-face comparison](../geometry/README.md). In particular, both
incident faces of any eligible edge use the same event that this edge
is weak. No assumption of symmetry of the point tuple enters.

After contraction with the supplied positive semidefinite factors and
the determinant substitutions, the lower polynomial has the form
$B+\sum_j c_j m_j$. Every remaining independent moment has absolute
value at most one. The [exact evaluator](../continuation/restricted.py)
computes $B-\sum_j|c_j|$ in rational arithmetic and rounds down for
display. Its count cut is absent. Thus the bound holds on every allowed
nonempty weak set at once, including all threshold boundary cases admitted
by the closed product intervals.

## Verification

From the `Certificates` directory on Worldstream with the replay environment enabled, run

```bash
python3 -B close455/replay.py
```

The [verifier](replay.py) checks the five contact prerequisites in order,
then verifies the degree-ten comparison. See the [replay log](check.log).
When the earlier exact checks have just run, calling
`close455.replay.verify(records[455])` reuses their proved contacts.
The entry point expects a verified record and never reads a saved contact
list as a proof.

## Proposal

The [search log](search.log) records the trial in Worldstream workspace
`~/thomson22_route/close455-NswwXu2u`. The untrusted numerical search
omitted triples with fewer than two mesh edges, then restored the omitted
tests at zero price. To repeat the proposal in a fresh directory, use

```bash
export PATH="$HOME/N16/env/py/bin:$PATH"
export OUT=$(mktemp -d "$PWD/trial-XXXXXXXX")
export PRIOR=2,3,4,5,7,8,10,11,12,13,15,16,17,18,21,22,23,24,27,28,30
D=10 BITS=32 FLOOR=1 bash continuation/search.sh 455 all10
```

The numbers in `PRIOR` are zero-based original eligible edge orbit
indices. The stored file is the 2,913,160-byte export `all10.qx` with
SHA-256 `36886d0e9e514894d816e4aa117f1a81a46be4e5ca376b9255373e8cedb45782`.
Discovery can vary with the numerical environment. Replay needs only
the supplied witness and the prerequisite comparisons.
