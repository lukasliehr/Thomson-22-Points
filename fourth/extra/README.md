# The 42 remaining meshes and their degree restrictions

> Historical checkpoint. The [handoff](../../HANDOFF.md) records the completed searches and nine remaining cases.

**Global optimality and uniqueness remain open.** Every global minimizer is congruent to the tetrahedral candidate or has one of the [42 listed completed meshes](weak.txt). The list is indexed from zero in [the original weak census](../../families/weak-open.g6). All 42 have an unresolved case with one or more inserted diagonals. The single unresolved all-contact mesh is [row 2](../strong.txt) of the 62 strong rows and is already included as weak row 264.

## Five further exclusions

The [coordinate theorem](../CHART.md) covers the candidate and the 47 graphs of the [previously checked input](../weak.txt). Five more [labelled inequalities](../../third/FOUR.md) each exclude a whole family of nonempty sets of inserted diagonals. The energy floors below are rounded down after charging all residual losses.

| Original weak ID | Triple degree | Certified energy floor |
|---:|---:|---:|
| 5994 | 4 | 185.2923132735031090 |
| 6672 | 4 | 185.2878430166276770 |
| 6678 | 8 | 185.2876717325184055 |
| 6926 | 4 | 185.2940079588613257 |
| 7128 | 4 | 185.2875564931178471 |

The smallest margin over $185.28753615$ is above $0.00002034$. On row 6678 the first rounded factors gave only $185.28748303$. The higher-precision factors gave a [strict exclusion](degree31.log) with 5,052 positive blocks and 66,297 moment variables. This removes the last mesh with two vertices of degree four.

The [replay](verified.log) removes these five rows from the 47 independently checked families. It first checks the five proposals in isolation against 160 rows, then performs the actual set subtraction. This leaves [42 weak cases](weak.g6), with the same single all-contact case already counted among those meshes. There are 31 asymmetric meshes, ten with group order two and one with group order four. The [single reconstruction order](../chart.html) applies to every remaining graph.

## Degree theorem

For a global minimizer take the [specific completion](../../maps/GEOMETRY.md) at threshold $.475$. Count inserted edges in the degrees. There is **at most one vertex of degree four and at most one vertex of degree seven**. All others have degree five or six. If both exceptional vertices occur they are adjacent. If only degree four occurs among the exceptions then all four of its neighbors have degree six. When both occur, at least two of the other three neighbors of the degree-four vertex have degree six. With no degree-four vertex, any degree-seven vertex has at least five neighbors of degree five. None of these degree counts is imposed on the graph before inserting the diagonals.

The [graph check](profiles.py) proves these statements by direct counting on the remaining meshes and on the candidate. Euler's formula gives $n_5=12-2n_4+n_7$ and $n_6=10+n_4-2n_7$. Only the following degree profiles can occur.

| $n_4$ | $n_5$ | $n_6$ | $n_7$ | Unresolved meshes |
|---:|---:|---:|---:|---:|
| 0 | 12 | 10 | 0 | 8 |
| 1 | 10 | 11 | 0 | 13 |
| 0 | 13 | 8 | 1 | 9 |
| 1 | 11 | 9 | 1 | 12 |

The candidate also has the first profile. In particular every minimizer has at least 20 vertices of completed degree five or six.

There is an additional combinatorial simplification. Eight residual graphs already have only degrees five and six. In 33 others one can change one diagonal to reach a triangulation of that type. For the sole remaining mesh, row 2729, two changes suffice. Its degree-seven vertex has seven neighbors of degree five, so one change cannot work. It would have to decrease the degree at both endpoints of an edge incident to this vertex, creating a new degree-four vertex. For each change $(u,v,w,z)$ printed in the [log](verified.log), replace $uv$ by $wz$. The verifier checks the two incident faces, the absence of the new diagonal and the absence of new nonfacial 3-cycles. This is purely a statement about triangulations. It does not assert that the changed diagonal would be selected geometrically.

## Verification

Run `python3 -B fourth/extra/check.py` from the extracted project root after the 47-row replay. Alternatively `JOBS=6 bash fourth/current.sh --new` runs both. Use `--checkpoint` or `--full` as described in the [top-level instructions](../../README.md) to start earlier. The supplementary stream is frozen separately from subsequent proposal searches. The one-day goal for finding and verifying a complete proof remains open.
