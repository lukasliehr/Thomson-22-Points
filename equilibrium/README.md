# Mandatory contacts on four completed meshes

The [exact replay](verify.py) excludes every weak assignment meeting any target set in the [ledger](ledger.tsv). A putative global minimizer on each of these meshes must therefore realize the indicated contacts. These are restrictions within the [nine weak families](../finish9/README.md). Every one of these four meshes still has assignments to test.

| Mesh | Originally eligible weak positions | Forced strong here | Eligible after these tests |
|---:|---:|---:|---:|
| 262 | 60 | 21 | 39 |
| 264 | 60 | 22 | 38 |
| 455 | 56 | 30 | 26 |
| 12279 | 60 | 26 | 34 |

Mesh numbers are zero-based in [the original weak census](../families/weak-open.g6). Orbit numbers are zero-based in the lexicographically sorted **original** set of weak-eligible edge representatives for that mesh. This ordering stays fixed through all exclusions. On 455, the four edges incident to the vertex of completed degree four are already strong before these calculations.

## Counting weak edges in a prescribed union

Fix a labelled realization with its inserted diagonals distinguished. Under the uniform graph automorphism average of the [labelled moment proof](../next/hybrid/README.md), let $m_e$ be the weak probability of an edge in the orbit of $e$. For a set $H$ of orbit representatives the integer
$$
N_H=\#\{\text{weak diagonals in the union of those orbits}\}
   =\sum_{e\in H} |\operatorname{Orb}(e)|m_e
$$
is invariant under this relabelling. The equality needs neither coordinate symmetry nor any independence of flags.

Consider the branch $N_H\ge 1$. In addition to the [four-point comparison](../third/FOUR.md), subtract a nonnegative multiple $q(N_H-1)$ from the energy minorant. This adds $q$ to the constant and subtracts $q|\operatorname{Orb}(e)|$ from each indicated weak mass coefficient. The exact test accepts only if the resulting constant minus the sum of absolute nonconstant coefficients exceeds $185.28753615$. The trial upper bound then rules out $N_H\ge1$. Since $N_H$ is a nonnegative integer, all the edges in the tested union are contacts. This argument handles any simultaneous choice of other weak edges.

The proof is inductive. The verifier checks each prerequisite orbit against the already proved contacts of that same mesh. It removes the listed prerequisites from the allowed set **before** constructing the fresh comparison, so the associated product lower bounds become $.475$. The [existing interval proof](../next/hybrid/README.md) applies with those known contacts, including stronger path lower bounds. Their weak states may be omitted. This also specializes the [four-state resolution](../third/FOUR.md) and [loss counts](../third/CONDITIONAL.md) to the reduced eligibility set. Only a passing rational test adds the new orbits to the result.

## Checking the files

Run from the root with assertions enabled and the replay dependencies installed.

```bash
python3 -B equilibrium/verify.py
python3 -B equilibrium/verify.py equilibrium/proofs/455{a,b}.qx
```

The first command verifies the whole directory and the second is a separate example. The exact verifier starts with no previously proved contacts beyond the initial geometry. Each invocation must include the prerequisites, in order. The Python entry point `equilibrium.verify.replay()` returns a mapping from mesh numbers to sets of original strong **edge representatives**. To use the result in another comparison, call `c.check_graph(row)` and subtract the returned set from `c.allowed` before constructing the checker.

Each file uses the [existing lossless transport](../third/transport.py). The extra `condition` stores the prerequisite and target orbit indices, the lower count, and a nonnegative price. With $b$ stored fractional bits the price in physical units is $q=\text{price}/(\text{divisor}\cdot 2^{2b})$. All stored tests use a lower count and divisor of one. The verifier reconstructs the original dyadic matrix factors, applies the count term exactly and returns the rational lower bound. The ledger reports the lower bounds rounded down to sixteen decimal places. They apply under the specified branch hypotheses.

## Reproducing a proposal

The solver is optional. In a fresh Worldstream directory use the project environment and a private output directory. For example, to repeat the search underlying `455b.qx` after the first exclusion, run

```bash
export PATH="$HOME/N16/env/py/bin:$PATH"
export OUT=$(mktemp -d "$PWD/trial-XXXXXXXX")
export D=6 SPARSE=1 PRIOR=2,4,5,11,16,18,22,23,24,28,30 GE=1:8,12,13,21,27
bash equilibrium/run.sh 455 trial
SCRIPT=export bash equilibrium/run.sh 455 trial 31 trial.qx
python3 -B equilibrium/verify.py equilibrium/proofs/455a.qx "$OUT/trial.qx"
```

Use the ledger fields for another search. Omit `PRIOR` where the ledger shows a dash. The shell driver compiles the two original numerical kernels in the output directory. The [branch model](branch.py) uses the degree-four four-point tests and the indicated triple degree. It relaxes the count threshold to $.99999$ numerically. The exact replay always uses one. With `SPARSE=1`, only triples containing at least two mesh edges are needed by the spoke and hinge tests. The exporter restores the other triple blocks at zero price. For 455b a 25-bit export missed the threshold after coefficient losses. The 31-bit export passes.

The [trial notes](trials.tsv) record numerical diagnostics that led to targeting relatively expensive weak positions. These include stationarity tests that projected the zero force at $i$ onto $x_j$ and onto $t_{ij}x_j$, using extra scalar Gram features for $f'(v)$ and $vf'(v)$ with $v=t_{ik}$. They yielded small gains on the hardest meshes. The stored proofs use the weak counts and the existing four-point forms alone. Only files accepted by the exact verifier contribute to the table.
