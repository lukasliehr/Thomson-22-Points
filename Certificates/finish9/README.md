# The nine weak families

At the global minimum of $E(X)=\sum_{i<j}(2-2x_i\cdot x_j)^{-1/2}$ on the unit sphere, either the configuration is congruent to the tetrahedral candidate or its [completion](../maps/GEOMETRY.md) occurs in [weak.g6](weak.g6) with at least one inserted edge. The [next stage](../continuation/README.md) reduces these nine cases to four.

## From 36 to nine

The [earlier calculation](../fourth/later/README.md) left 36 weak families and proved the entire 60-contact branch. The last Worldstream collection used a different, earlier starting point. Its [log](records/union.log) removes 50 rows from the 59-row checkpoint. Of these, 23 had already been removed on the route to 36. We retain just the [27 new IDs](closed.txt) and their [packed factors](packed). Every comparison is on the full weak family of a single mesh. The [ledger](ledger.tsv) gives the energy floors after coefficient errors for each row. The smallest is $185.2876055216060741$, above $U=185.28753615$.

[check9.py](check9.py) verifies the previous 36 graph records and empty strong stream. It checks the ordered partition against the original weak graph6 bytes, unpacks all 27 proposals using their canonical data hashes, and recomputes the signed angular supports and exact contractions. See the [four-point derivation](../third/FOUR.md) and [conditional angle proof](../third/CONDITIONAL.md). All 27 use triple degree four, the spoke basis, four edge states, endpoint-weighted position tests and cross-product forms. Two needed 31 fractional bits in the stored factors, the rest use 23. Only a strict rational inequality removes a row.

The [latest replay](records/delta.log) therefore leaves 9 weak and 0 strong cases. Each mesh number is a zero-based line in [families/weak-open.g6](../families/weak-open.g6), irrespective of its position in a shorter list. A weak assignment must include one to six inserted diagonals. A switch of a diagonal in the next table is a different operation and says nothing about the weak status of that edge.

## One template for all ten possibilities

After relabelling, each of the nine remaining meshes and the candidate is obtained from **row 12279 by at most two diagonal replacements**. Only six positions in this one template are needed.

| Position | Template edge | Other diagonal |
|:---:|:---:|:---:|
| A | 0–2 | 1–3 |
| B | 0–6 | 1–5 |
| C | 1–8 | 2–7 |
| D | 5–13 | 6–12 |
| E | 8–9 | 2–16 |
| F | 19–21 | 18–20 |

[template.tsv](template.tsv) records the six choices and the permutation taking **template label to original graph label**. The graph-only [checker](template.py) confirms that the six edges have disjoint pairs of incident faces and checks every adjacency. Deleting the six gives one common plane graph with 54 edges, 28 triangles and six quadrilaterals. These six cells describe the comparison template. The actual contact quadrilaterals may occur elsewhere. The 54 common edges have products above $.334978$. At least 48 are actual contacts. The union of the triangulations has 66 edges, leaving 165 pairs which are always noncontacts in this labelling.

The [orientation audit](template.log) also constructs a single placement order using 20 of the common triangular faces. Start with the pair $(0,3)$, then use two products at each new vertex in the order printed by the audit. On each face use the positive signed volume after choosing a global reflection. The induction, the face determinant lower bound $.047$ and the analytic reconstruction formula follow from [the coordinate proof](../fourth/CHART.md). The inverse norm 17 and the $.00122$ exclusion in that proof use the **older** measurement list starting at $(4,5)$. They would need to be recalculated to use them on the new list.

## Bounds and search data

Every residual family already has a [stored lower-bound certificate](../third/floors). The [floor evaluator](../third/low.py) subtracts the multiplier requiring a nonempty weak set, so its result also bounds any actual weak realization. It charges every remaining nonconstant coefficient by absolute value. The following rigorous bounds are rounded down to 12 decimal places. The last column gives the best numerical dual value in the [saved trials](attempts.tsv), for prioritization only. Both columns use total unordered energy.

| Original row | Switches | Group order | Degrees 4, 7 | Certified floor | Trial value |
|---:|:---:|---:|:---:|---:|---:|
| 262 | BD | 2 | 0, 0 | 185.263800903042 | 185.26440591 |
| 264 | B | 2 | 0, 0 | 185.255572802318 | 185.25615466 |
| 454 | A | 1 | 1, 0 | 185.284022258426 | 185.28475021 |
| 455 | C | 2 | 1, 0 | 185.270938342107 | 185.27150684 |
| 5997 | BE | 2 | 0, 0 | 185.281135989852 | 185.28174317 |
| 10154 | DF | 2 | 1, 1 | 185.282912509676 | 185.28352696 |
| 12272 | D | 1 | 1, 1 | 185.277961683331 | 185.28452324 |
| 12279 | none | 4 | 0, 0 | 185.258724450142 | 185.27128467 |
| 12280 | E | 1 | 0, 0 | 185.270516148081 | 185.28236898 |
| 10157 | BF | 24 | 0, 0 | [Candidate case settled](../third/reference/README.md) | — |

The minimum of the certified floors occurs at 264. Combining the nine lower bounds with the [candidate enclosure](../local/LOCAL.md), the [earlier exhaustive coverage](../README.md#ledger) and all strict exclusions gives
$$
185.2555728023 < E_{22} < 185.28753615.
$$
This strengthens the earlier bound because the previously limiting row 453 is among the new strict exclusions. No new numerical optimization is needed for the stronger lower endpoint. Row 264 corresponds to the old all-contact row 2 only when all 60 edges are required strong. Its weak family remains open.

## Reproduction

From the `Certificates` directory use `bash replay.sh --inventory` for the file checks and template, or `JOBS=6 bash replay.sh --delta` to recheck this stage assuming the 36-row result. The [handoff](../README.md) lists earlier starting points, search commands and the remaining work.
