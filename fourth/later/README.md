# All 60-contact minimizers are tetrahedral

> Historical checkpoint. The [handoff](../../HANDOFF.md) records the completed searches and nine remaining cases.

**Theorem under the preceding computer-assisted reductions.** Let $X$ be a global minimizer for the 22-point Coulomb problem on the unit sphere, and join two points when their dot product is at least $.475$. If this graph has 60 edges, $X$ is congruent to the tetrahedral candidate. If $X$ is noncongruent, its graph has **54 to 59 edges and one to six quadrilateral faces**. Its specific completion belongs to [36 explicit triangulations](meshes.txt).

Global optimality and uniqueness remain open. A record describes a necessary case. No realization is claimed for any of the 36.

## Why the first assertion now holds

The separate [conditional proof on the candidate contact graph](../../candidate/README.md) and [local theorem](../../local/LOCAL.md) give the conclusion for that graph. For every other graph the preceding [all-contact census](../../README.md#ledger) and [additional checks](../../next/strong/additional/README.md) left only original row 2 of the 62 strong rows. The [last checker](replay.py) compares its full graph6 record to original weak row 264 byte for byte. It uses this identification solely to reuse the graph reader.

The new [degree-eight comparison](solid/264.qx) has **all 60 edges strong**. In the [verifier](../../third/verify4.py) the list of eligible weak edges is set to the empty set and the constraints requiring at least one weak edge are omitted. Each face has the all-strong state alone. Every edge therefore has interval $[.475,.795]$. The degree-19 one-variable Coulomb minorants, labelled triple tests, face-height constraints, spherical angles and [four-label forms](../../third/FOUR.md) are valid for that entire graph. The four-label forms include the cross-product Gram, endpoint-weighted position Gram and symmetric traceless Gram. Symmetry averaging relabels the entire configuration. No invariance of the coordinates is required.

The [search](search.log) gave the rounded factors. The exact [replay](verified.log) uses 7,727 positive blocks and 119,428 moment variables. With 26 fractional bits and the full coefficient error charged, it gives
$$
 E(X)\ \ge\ 185.2876477835488768 > 185.28753615.
$$
This contradicts the candidate upper bound with margin over $.00011163$. This last exclusion is specific to the all-contact case. Mesh 264 remains on the list when there is at least one insertion. The bounds on the number of edges and quadrilaterals now follow from the earlier [incidence and counting theorem](../../degrees/README.md).

## The residual list

The [previous checkpoint](../extra/README.md) left 42 weak cases and one overlapping all-contact case. Six further labelled comparisons exclude 5189, 5190, 5191, 5192, 5998 and 6018 in their weak cases. These six and the earlier exclusions account for 124 of the 160 input families, including the candidate. The [weak list](weak.txt) and [union](meshes.g6) now describe the same 36 meshes. The [all-contact stream](strong.g6) is empty. The two intermediate counts printed by the inner four-point checker refer to its original 160-row input. The final set subtraction uses the 42-row input and the separate strong test.

Every minimizer still satisfies the [degree theorem](../extra/README.md#degree-theorem) and the [41-measurement reconstruction](../CHART.md). The only possible completed degree profiles, counting the remaining cases, are

| $n_4$ | $n_5$ | $n_6$ | $n_7$ | Residuals |
|---:|---:|---:|---:|---:|
| 0 | 12 | 10 | 0 | 8 |
| 1 | 10 | 11 | 0 | 9 |
| 0 | 13 | 8 | 1 | 9 |
| 1 | 11 | 9 | 1 | 10 |

There are 25 asymmetric meshes, ten with automorphism group of order two and one with order four. A further [two-template theorem](TWO.md) shows that the 36 and the candidate all come from at most two diagonal replacements in one of two explicit degree-five/six triangulations.

## Replay

From the extracted project root, after the 42-mesh checkpoint, run

```bash
export PATH="$HOME/N16/env/py/bin:$PATH"
python3 -B fourth/later/replay.py
python3 -B fourth/later/two.py
```

The [combined driver](../latest.sh) accepts the replay depths in the [top-level instructions](../../README.md#replay-on-worldstream). The small separate coordinate archive assumes the 47-mesh checkpoint and omits the later proofs. The full archive includes the final comparisons and all three labellings. Further automatic collection on Worldstream begins from the 59-row checkpoint, so counting additions to the different checkpoints separately would duplicate many rows.
