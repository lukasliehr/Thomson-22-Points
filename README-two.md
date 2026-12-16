# The 22-point Thomson problem

**Global optimality and uniqueness remain open.** Every global minimizer is congruent to the tetrahedral reference or has one of **two possible contact graphs**, both proper subgraphs of the reference. Both remaining cases have geometric completion 264 in the [original weak stream](families/weak-open.g6). All other weak completions and all nonreference all-contact cases have been excluded in the staged proof.

**[Continue from the handoff](HANDOFF.md)** · [Two-cell theorem](sparse22/TWO.md) · [Proof of the common graph](sparse22/README.md) · [Remaining cases](sparse22/open.tsv) · [Exact lower bounds](sparse22/bounds.tsv) · [Verification](sparse22/VERIFICATION.md)

The [certified bounds](sparse22/bounds.tsv) for unordered Coulomb energy on the unit sphere are

$$
185.28408950788 < E_{22} < 185.28753614931 .
$$

At product threshold $.475$, **every global minimizer has at least 58 contacts** and every point has degree five or six. After a relabelling, the same [58 pairs](sparse22/common58.txt) are contacts on the reference and every competitor. They bound 36 triangles and two vertex-disjoint quadrilaterals. The only possible change to the contact graph is the loss of $(7,16)$ and possibly $(3,11)$.

| Contacts | Missing reference edges | Inserted diagonals on 264 |
|---:|---|---|
| 59 | $(7,16)$ | $(8,15)$ |
| 58 | $(7,16),(3,11)$ | $(8,15),(3,11)$ |

The [33-contact theorem](sparse22/TWO.md#thirty-three-actual-contact-measurements) determines any global minimizer up to an orthogonal transformation from 33 prescribed contact products. The [small-circle bound](sparse22/TWO.md#distance-from-the-candidate) forces any competitor outside Gram radius $.4305$ in the common labels. The [local angle tests](sparse22/TWO.md#six-local-inequalities-using-only-the-guaranteed-contacts) constrain just the products on the shared graph.

[Four-point inequalities](third/FOUR.md) · [Joint two-face comparison](geometry/README.md) · [Candidate completion](third/reference/README.md) · [All-contact theorem](fourth/later/README.md) · [Sources](SOURCES.md)

## Candidate

For unordered Coulomb energy on the unit sphere, take the following three orbits.

* Six signed coordinate vectors.
* Four normalized sign vectors with positive sign product.
* Twelve normalized signed permutations of $(1,1,s)$ with negative sign product.

Here $s$ is the unique critical parameter of that one-dimensional family in $[.1996,.1998]$. The [interval proof](local/LOCAL.md) gives
$$
s=0.199701665176688896565839616761\ldots,
\qquad E(P)=185.287536149307582043997206980445\ldots .
$$
The [full enclosures](local/local.log) have widths $10^{-104}$ and $10^{-100}$ respectively. The signed permutations preserving the tetrahedron give exactly 24 orthogonal symmetries. The candidate hull has 60 edges and 40 triangular faces.

Put $g(X)=(x_i\cdot x_j)_{i<j}$. The candidate has strictly smaller energy than any noncongruent labelled tuple with $\|g(X)-g(P)\|_2\le.365$. A smaller proof with no stored cubic tensor gives radius $.0749$. For a low-energy stationary tuple **having the actual candidate contact graph** at product threshold $.475$, the [degree-ten certificate](candidate/README.md) forces radius below $.056727$ even after allowing for the integer reference error. It needs no prior symmetry assumption and no preliminary box subdivision. The [four first-occupied orbit certificates](third/reference/README.md) rule out every nonempty choice of inserted diagonals on this same triangulation.

## Why this route is smaller

The [marked stationary inequalities](structure/README.md) and [count bounds](degrees/README.md) leave a plane graph with at most six quadrilaterals. Filling the faces and then branching on every possible set of deletions would be expensive. Instead an [uncharged pole](hole/README.md) proves that every direction has a particle at product above $.817$. This forces a completion with a certified lower product $.334978$ on **all** its edges and a positive-semidefinite constraint on every triangle. One [22 KB certificate](spectral/finalxp.json) can consequently be reused on the entire triangulation census.

The two final branches distinguish threshold contacts from inserted diagonals. In the weak branch an additional [discrete comparison](families/README.md) uses local choices at vertices and pairs. The price terms cancel exactly on every consistent assignment. One set of matrices can therefore rule out a large set of possible contact graphs at once.

## Ledger

| Stage | Cases left | Evidence |
|---|---:|---|
| All 4-connected sphere triangulations, 22 vertices | 765,598,927 | [Degree census](maps/totals.py) |
| Completion restrictions | 62,083,314 | [Eight generation batches](maps/complete.txt) |
| First rank-three comparison | 114,763 | [61,968,551 strict exclusions](maps/pass.log) |
| Second rank comparison and star counts | 98,282 | [Second pass](finish/pass2.log) |
| **No insertion**, after degree restrictions and the solved candidate | 22,473 | [Partition](finish/full.log) |
| Tighter rank and degree-seven Legendre tests | 833 | [Univariate bounds](sieve/strong.log) |
| Short and deeper subdivision trees | 63 | [Trees](sieve/deeper.log) |
| Entire graph of the other numerical minimum excluded | **62** | [Open all-contact list](endgame/strong.g6) |
| **At least one insertion**, starting again from 98,282 | 20,539 | [First family pass](families/weak.log) |
| More accurate proposals, same exact comparison | **16,060** | [Open weak families](families/weak-open.g6) |
| Stationary polynomial added to family prices | 5,726 | [Stationary comparison](next/global/README.md) |
| Oriented edge coordinates, angle sums and Delaunay inequalities | 361 | [Face comparison](next/charts/README.md) |
| Weak flags and closed product cuts | 166 | [Three forests](next/cells/README.md) |
| Conditional weak moment tests | 160 | [Earlier checkpoint](next/RESULT.md) |
| Labelled comparisons on weak families | 60 | [100 verified witnesses](third/ledger.tsv) |
| Weak case of the candidate triangulation | 59 | [Orbit cover](third/reference/README.md) |
| Additional degree-four comparisons | 47 | [Twelve exact exclusions](fourth/core.log) |
| Further degree-four and degree-eight comparisons | 42 | [Supplement](fourth/extra/verified.log) |
| Six further comparisons | 36 | [Penultimate stream](fourth/later/meshes.g6) |
| 27 further four-point comparisons | 9 | [Exact arithmetic and floors](finish9/records/delta.log) |
| Degree-six and joint two-face comparisons | **4** | [Five verified exclusions](continuation/README.md#five-strict-exclusions) |
| New degree-ten comparison and a four-case cover | 2 | [Exclusions of 455 and 262](sparse22/README.md#removing-455-and-262) |
| Labelled orbit and singleton comparisons | **1** | [Final mesh and contact restrictions](sparse22/TWO.md) |
| **No insertion**, resuming from the 62 above | 1 | [All-contact witnesses](next/strong/additional/README.md) |
| Last all-contact exclusion | **0** | [Degree-eight witness](fourth/later/README.md) |

A record represents a mesh with restrictions on its products. In the weak branch it covers nonempty sets of at most six inserted edges. A record need not be geometrically realizable. The two branches are disjoint as conditions on realizations. The last all-contact case, original strong row 2, is original weak row 264. Only its weak case is still open. The [47-row replay](fourth/core.log), [graph audit](fourth/atlas.log), [five exclusions](fourth/extra/verified.log), [seven more checks](fourth/later/verified.log), [the 27 checks](finish9/records/delta.log), [the four-mesh replay](continuation/replay.log) and [the final comparisons](sparse22/cover.tsv) give the union.

## From 46,221 possibilities to one mesh

Starting from [four meshes](continuation/README.md), a degree-ten inequality removes [455](close455/README.md). Specifying weak edges and averaging only over permutations preserving the hypotheses lets one contradiction force an entire orbit of contacts. [Three generating functions](sparse22/README.md#proof-of-the-reduction) then leave 119 possible markings up to automorphisms. Four tests close 262. The remaining comparisons reduce the graph to four disjoint cells and finally to two. The last singleton comparison on 12279 clears the energy cutoff by more than $.00000853$ after the exact error charge.

The [last exclusion](sparse22/TWO.md#eliminating-the-last-singleton-outside-the-reference-graph) uses the fact that a prescribed insertion set fixes the possible states of every edge. Removing 2,115 moments of impossible events makes this comparison strict. In both remaining cases the diagonal $(8,15)$ is inserted and the only undecided contact is $(3,11)$.

## Replay on Worldstream

Use the [replay dependencies](requirements.txt) with Python assertions enabled. The full route uses little-endian Linux, Bash, GNU core utilities, GCC and G++ with C++20 and signed 128-bit integers, LAPACK and BLAS. The original census needs at least 7 GB temporary space. From the project root on Worldstream, the following commands provide separate checks.

```bash
export PATH="$HOME/N16/env/py/bin:$PATH"
bash replay.sh --inventory
JOBS=6 bash replay.sh --tail
JOBS=6 bash replay.sh --nine
bash replay.sh --33
bash replay.sh --distance
```

See the [replay table](HANDOFF.md#replay-depths) for assumptions and longer routes. The [census record](verification/README.md), [earlier Worldstream replays](finish9/records/README.md), [four-mesh checkpoint](continuation/VERIFICATION.md) and [latest verification](sparse22/VERIFICATION.md) give the staged provenance. Intermediate counts in earlier documents refer to the indicated checkpoint. The [original strategy](ROUTE.md) and [exploratory code](research/README.md) are separate from acceptance.
