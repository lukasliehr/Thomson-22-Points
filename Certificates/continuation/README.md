# From nine completed meshes to four

Assume the [nine-family checkpoint](../finish9/README.md). For unordered Coulomb energy on the unit sphere, a global minimizer is congruent to the tetrahedral reference or has a weak completion on one of **262, 264, 455, 12279**. All four are zero-based labels in [the original weak list](../families/weak-open.g6). The [remaining stream](weak.g6) is in this order. The all-contact stream stays empty.

In particular **every global minimizer has contact degree at most six** at threshold $.475$. Every inserted diagonal has an endpoint of completed degree six. Only mesh 455 can have a vertex of completed degree four. It has exactly one such vertex, surrounded by four vertices of completed degree six. Deleting a weak edge can lower a degree further, subject to the known minimum of four.

There is a [37-product reconstruction](FORCES.md) common to the four cases and the reference. It eliminates two unknown points using the force equations, with a uniform contraction bound. The following [reduction](../sparse22/README.md) treats the four surviving meshes.

## Five strict exclusions

The cutoff is $U=185.28753615$. All decimal lower bounds here are rounded down after the rational error charges. Each row below excludes every admissible nonempty weak set on its mesh, with no symmetry assumption on the points.

| Row | Triple degree | Test on the two incident faces | Verified energy floor |
|---:|---:|---|---:|
| [454](pack/454.qx) | 6 | Four-label comparison | 185.2878655140684286 |
| [5997](../geometry/proofs/5997.qx) | 4 | Conditional | 185.2878573762790740 |
| [10154](../geometry/proofs/10154.qx) | 4 | Conditional | 185.2876201003772003 |
| [12272](pack/12272.qx) | 6 | Four-label comparison | 185.2876893640866063 |
| [12280](joint/12280.qx) | 6 | Conditional | 185.2882646877985087 |

Rows 454 and 12272 use the [four-point forms](../third/FOUR.md) with the four-state edge split and the [signed angle, rim and lost-path tests](../third/CONDITIONAL.md). On 12272 the first 23-bit export reached just $185.2874829754$ after losses. The stored 31-bit export passes. The three other meshes use the [new conditional comparison](../geometry/README.md). The insertion event is shared across the full four-label patch. In that event the supporting plane of the chosen diagonal gives signed row sums of the Gram adjugate. The same degree-four calculation can use those signs against every endpoint weight. No lower bound is inferred from a solver exit.

## Restrictions within the four remaining cases

The [initial conditional cuts](../equilibrium/README.md) force sets of genuine contacts. Further [conditional factors](rules) apply the two-face comparison with these prerequisites. Let $S$ be a union of edge orbits, $N_S$ its actual number of insertions and $k$ an integer. In the orbit average, $N_S=\sum_{e\in S}m_e$ when the sum is over individual edges. In the branch $s(N_S-k)\ge0$, with $s=1$ or $-1$, subtract $q s(N_S-k)$ for any nonnegative $q$ from the lower comparison. This can only decrease the lower bound on that branch. A result above $U$ therefore excludes the branch. For $s=k=1$ this forces all of $S$ strong.

The [restricted checker](restricted.py) verifies the prerequisites in the original orbit order, removes those orbits from weak eligibility, rebuilds both conditional patches and charges the absolute value of every residual coefficient. The price is stored in the same units as the squared dyadic matrix factors. Sparse searches use only triples containing at least two mesh edges. Every missing triple test is restored at zero price, so the exact checker uses its full original moment list.

These additional count restrictions have geometric content, in **original graph labels**.

* On 262 at least one of $(2,3),(5,6),(11,18),(15,21)$ is a contact. The [four-insertion branch](rules/262-four.qx) has energy at least $185.2891019867630584$.
* On 12279 at least one of $(0,6),(4,10),(8,15),(19,21)$ is a contact. The [four-insertion branch](rules/12279-four.qx) has energy at least $185.2882061385780885$.
* On 455 at most **two** of $(0,1),(0,3),(1,9),(3,9)$ can be inserted. The [three-or-more branch](rules/455-wheel.qx) has energy at least $185.2888540347950008$. These four edges form the link of vertex 2. All its spokes are genuine contacts. Consequently at least two of the four original sectors there are triangles.
* On 455 there must be **at least two insertions**. The [one-or-fewer comparison](rules/455-single.qx) bounds energy below by $185.2876682047452970$ on that branch. Its tested set consists of every eligible edge after the initial contact exclusions.

The [edge audit](markings.py) finds no remaining weak position between two vertices of completed degree five. In particular the [last such orbit on 262](rules/262-strong-degree-19.qx) and [the last one on 264](rules/264-strong-plus-31.qx) are excluded. Since degree-four endpoints cannot lose a contact, every insertion touches a vertex of completed degree six. If the threshold graph has exactly one quadrilateral, the 455 case is impossible. The other three completed meshes have only degrees five and six. Deleting their one weak diagonal creates at most one degree-four vertex.

The [exact ledger](ledger.tsv) reports each comparison. Only entries labelled `closed` remove a mesh. Entries marked `mask` or `rule` are conditional contradictions. [restrictions.json](restrictions.json) gives the union of the newly forced edges under `strong` and the excluded count conditions as triples $[S,s,k]$. The automatic ban on edges incident to a vertex of degree four applies in addition.

## Bounds

| Row | Bound valid on the remaining branch | Evidence |
|---:|---:|---|
| 262 | 185.2738926566961751 | [Degree six](../geometry/floors/262.qx) |
| 264 | 185.2674384915433977 | [Degree eight with mandatory contacts](limited/264.qx) |
| 455 | 185.2828025397897210 | [Degree eight with mandatory contacts](limited/455.qx) |
| 12279 | 185.2712830600359332 | [Degree eight](floors/12279.qx) |

The old [unrestricted floor evaluator](../third/low.py) suffices for 12279. An archived numerical iterate was rounded and passed through that evaluator. For 264 and 455 the conditions removed by the earlier contact cuts have already been contradicted. On the complement, `limited` checks a lower bound with those contacts fixed and no additional count hypothesis. The previously certified [reference energy](../local/LOCAL.md) is above all four floors. Taking the minimum of the applicable bounds and the reference gives

$$
185.26743849154 < E_{22} < 185.28753614931 .
$$

## The geometry of the residual list

Start at 12279 and delete the four edges in the following table. Their adjacent face pairs are disjoint, and the sixteen vertices in the four quadrilaterals are distinct. The graph left has 56 edges and 32 triangles. Only vertices 9 and 13 have degree six, and the other twenty vertices have degree five.

| Site | Original edge | Other diagonal |
|:---:|:---:|:---:|
| 1 | $(0,6)$ | $(1,5)$ |
| 2 | $(4,10)$ | $(3,11)$ |
| 3 | $(8,15)$ | $(7,16)$ |
| 4 | $(19,21)$ | $(18,20)$ |

Every one of the sixteen diagonal words gives a classified mesh. Words of weight zero or four give 12279. Weight one or three gives 264. At weight two, $0110$ and $1001$ give the reference 10157, and the other four give 262. The exceptional 455 instead uses one replacement $(1,8)\to(2,7)$ from the original mesh. The [permutations](switches.tsv) take template labels to original labels and the [graph check](structure.py) verifies every adjacency. These switches classify triangulations. They impose no weak designation on their own.

Choose the representatives $1100,0100,0000$ and the exceptional flip for the four competitors. They now share 57 edges and 34 faces. Including the reference $0110$ leaves 56 shared edges and 32 common faces in this choice of representatives. This second shared graph differs from the graph obtained by deleting the four vertex-disjoint edges above. See the [force proof](FORCES.md) for the placement order and a uniform separation in one of the measurements.

## Finite work list

| Row | Newly forced contacts | Eligible weak positions left | Labelled sets | Sets up to mesh automorphisms |
|---:|---:|---:|---:|---:|
| 262 | 43 | 17 | 8,996 | 4,537 |
| 264 | 38 | 22 | 40,684 | 20,430 |
| 455 | 40 | 16 | 8,562 | 4,361 |
| 12279 | 36 | 24 | 67,194 | 16,893 |
| Total | 157 | 79 | 125,436 | 46,221 |

The totals count positions separately on each mesh. The four initially ineligible spokes on 455 are omitted from both edge columns. Each completed mesh has 60 edges. With 59 actual contacts, only 27 marking orbits remain, nine on 262, twelve on 264 and six on 12279.

[markings.py](markings.py) enumerates a superset of surviving designations. Starting with each eligible mesh edge once, it adds edges in increasing order and stops at six. It removes the other two sides of each incident triangle from future choices. Each inserted edge lowers two degrees and adds one quadrilateral sector at each of its four corners. A vertex of final contact degree four can have at most four such sectors. A vertex of degree five or six can have at most three by the [degree-five angle bound](../next/spectral/README.md#incidences-at-degree-five) and [completion proof](../maps/GEOMETRY.md). The replay verifies the scalar angle bounds with Arb. Four sectors at a vertex still of degree at least five cannot be repaired by a later insertion, since lowering the degree adds yet another sector.

The [degree counts](../degrees/README.md) give at most five vertices of contact degree four, or four with one insertion, since completed degrees are at most six. For each nonempty set surviving these tests and the energy restrictions, count how many verified graph automorphisms fix the set. Dividing the sum by the group order gives the number of orbits. These [counts](markings.tsv) are upper bounds for the discrete search. They do not imply that any counted designation is realizable.

[orbits.py](orbits.py) independently loops over combinations, tests each complete marking and selects the lexicographically first image. It reproduces both count columns by size and checks the [explicit work list](orbits.tsv.xz). The last field gives the inserted edges in original labels. The [profile](profile.tsv) groups the representatives by the numbers of insertions and contact vertices of degree four.

## Verification

The [verification record](VERIFICATION.md) lists the separate replays and their starting assumptions. Run `JOBS=5 bash replay.sh --four` from the root to assume the nine-family handoff and recompute this stage. [replay.py](replay.py) checks the ordered partition, the energy floors and strict inequalities, the common reconstruction and the marking counts. It compares all generated tables with the stored versions. [Search instructions](SEARCH.md) give the proposal settings. The longer replay depths in the [handoff](../README.md) include this stage automatically.
