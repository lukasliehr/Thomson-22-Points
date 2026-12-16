# The 47 remaining triangulations and one common coordinate system

> Historical checkpoint. The [handoff](../HANDOFF.md) records the completed searches and nine remaining cases.

**Global optimality and uniqueness are open.** Combining the earlier exhaustive reduction, the [four-point inequalities](../third/FOUR.md), the [candidate completion proof](../third/reference/README.md) and [12 further exclusions](core.log) gives the following statement for the unordered Coulomb energy on the unit sphere.

Every global minimizer is congruent to the tetrahedral candidate or has a completion among [47 triangulations](weak.txt). The corresponding [graph6 stream](weak.g6) has one line per mesh. All 47 have an unresolved case with at least one inserted edge. One also has an unresolved case with 60 genuine contacts. The [strong record](strong.txt) is original strong row 2, exactly weak mesh 264. A surviving case need not be realizable. The [absolute energy interval](../third/BOUND.md) is
$$
 185.2503298473 < E_{22} < 185.28753615.
$$

[Mathematical proof of the new coordinates](CHART.md) · [Interactive reconstruction](chart.html) · [Finite checks](atlas.log) · [Interval checks](inverse.log)

## Three structural reductions

Number the graphs by their zero-based row in [the 16,060 original families](../families/weak-open.g6). The reference completion is row 10157. It is included alongside the 47 remaining possibilities in all three statements below. A permutation in a table sends position $i$ to the entry at index $i$ in the original row's vertex numbering. The three tables use **different labellings**. Each applies universally, but their constraints cannot be combined on the same labels without applying the corresponding permutations.

1. **Three diagonal replacements suffice.** Starting with row 12280, replace at most three diagonals, in quadrilaterals formed by pairs of triangles with disjoint face interiors. This obtains every one of the 48 graphs up to relabelling. The [explicit replacements](labels/three.tsv) use zero changes once, one change six times, two changes 21 times and three changes 20 times. They are graph operations. They imply no assertion that switching a diagonal in a given geometric configuration preserves the Delaunay property.
2. **A common graph with 50 edges.** Delete the ten specified sides from row 264. No two share a face. This leaves 20 triangles and ten quadrilaterals, with ten vertices of degree four and twelve of degree five. Each of the 48 completions is recovered by [one ten-bit word](labels/ten.tsv) choosing the original or the opposite diagonal in each quadrilateral. All words differ from the candidate's in at most six positions. The reference word is `0000010000` and the only remaining fully contacted word is `0000000000`. The latter changes just the pair $(7,16)$ of the candidate to $(8,15)$. Every global minimizer consequently admits a labelling with at least 44 true contacts among these same 50 edges, since at most six completion edges can be weak. All 50 products exceed $.334978$. The other 161 pairs outside the 50 shared edges and 20 possible diagonals are noncontacts.
3. **A common analytic reconstruction.** The [third table](labels/shared.tsv) gives 49 common edges and 160 common nonedges. Its shared drawing has 22 triangular, five quadrilateral and two hexagonal faces. Twenty of the 22 oriented triangles suffice to recover every position from the [same 41 measurements](CHART.md), up to a common orthogonal transformation, with no branching on signs. The inverse estimate forces every competing minimum outside a fixed ellipsoid around the candidate.

The 50-edge and 49-edge subgraphs are subgraphs of the **completed** mesh. In particular their larger cells are formed by deleting edges for the purpose of comparison. The actual threshold graph still has only triangles and quadrilaterals as faces.

## Consequences for a short certificate

The 41 inputs have a direct geometric meaning. All of them are products in $[.334978,.795]$. Under the same labelling, among the 160 fixed nonedges, 59 have no common neighbor in any allowable completed mesh. Another 27 have at most one. They therefore have upper product bounds $.115$ and $.435$, respectively. The other 74 have the upper bound $.475$. The [checker](atlas.py) calculates these classes by taking the maximum over the tables.

The remaining 22 pairs in these labels form eleven complementary pairs of diagonals. In each pair $e,f$ exactly one belongs to the completion. For example $e=(0,6)$ and $f=(1,5)$ are complementary. Set $l=.334978$, $a=.475$ and $b=.795$. A necessary two-variable domain is
$$
 ([l,b]\times[-1,a])\ \cup\ ([-1,a]\times[l,b]).
$$
In particular $t_e+t_f\le a+b$. Either member of the pair can be the weak diagonal. A stronger, still small relaxation keeps a probability vector over the 47 explicit rows and disintegrates the pair or face moments according to that vector. Marginals for an edge's presence can be computed as sums of row probabilities. Matching these same sums across adjacent faces keeps the discrete choices consistent. The [four-state split](../third/FOUR.md) would then apply within the event that the edge is present. This last proposal for a joint comparison has yet to produce a global certificate. A blind Cartesian subdivision of 41 intervals would be impractical.

## Checkpoint and verification

The arithmetic after the 160-family checkpoint now removes 112 families by labelled comparisons and the reference by its four orbit comparisons. Among the 112, 111 use four-label tests, 52 use the full four-state edge split, and 105 need only degree four on triples. The [first ledger](../third/ledger.tsv) records 100. The [additional replay](core.log) verifies 12 new rows, all asymmetric. Its inner four-point check first tests those rows against the fixed 160 inputs. The outer combination then intersects with the earlier 59, producing 47. The remaining group orders are 1 on 34 rows, 2 on 11 and 4 on two. The [degree restrictions](../third/README.md#structural-conclusion) still apply.

From the extracted project root on Worldstream, one command verifies the new checks starting from the previous 160 weak and four strong rows.

```bash
export PATH="$HOME/N16/env/py/bin:$PATH"
JOBS=6 bash fourth/all.sh --new
```

Use `--checkpoint` for the older 16,060 weak and 62 strong inputs, or `--full` for the census as well. Run `bash third/absolute.sh` separately for the optional floor. The interval calculation in `fourth/inverse.py` rechecks the candidate parameters. It uses the earlier candidate contact graph theorem and local basin for the final implication. The complete result relies on the earlier geometry, plantri enumeration and arithmetic verifiers. Verification has been performed by stages. The cost of the missing proofs is unknown.

After the [59-mesh checkpoint](../third/README.md) the commands `bash fourth/check.sh` and `python3 -B fourth/inverse.py` suffice. The graph-only deductions can be checked in isolation with `python3 -B fourth/atlas.py` using just the standard library and the included graph reader. The three explicit label tables together take about 10 kB. Their discovery required a discrete search. The proof checks their entries directly.

Further bounded searches on Worldstream use the [separate collection procedure](../third/SEARCH.md#active-comparison-and-independent-collection). Its input is the 59-mesh checkpoint. This means it includes the new 12 rows when they are available. Counts in that stream cannot be subtracted again from 47. Only the union of verified exclusions is significant.
