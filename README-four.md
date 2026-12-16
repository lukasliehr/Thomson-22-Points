# The 22-point Thomson problem

**Global optimality and uniqueness remain open.** The computer-assisted proof now leaves **four weak families and no all-contact cases**. The tetrahedral candidate is locally unique. A noncongruent global minimizer must have one to six quadrilaterals in the contact graph and complete to one of **262, 264, 455 or 12279**, indexed from zero in [the original weak stream](families/weak-open.g6).

**[Continue from the handoff](HANDOFF.md)** · [Five new exclusions and remaining cases](continuation/README.md) · [37-product theorem](continuation/FORCES.md) · [Exact ledger](continuation/ledger.tsv) · [Remaining designations](continuation/markings.tsv)

The [certified energy bounds](continuation/README.md#bounds) for the unordered energy of 22 points on the unit sphere are

$$
185.26743849154 < E_{22} < 185.28753614931 .
$$

At threshold $.475$, every global minimizer has contact degree at most six. Every inserted diagonal has an endpoint of completed degree six. In a common labelling the four possible competing triangulations share 57 edges and 34 triangular faces. The [exact energy comparisons](continuation/README.md#five-strict-exclusions) exclude five of the [nine previous families](finish9/README.md). Row 264 is settled with all contacts present. Its weak case is still open.

[Four-point inequalities](third/FOUR.md) · [Common coordinates](fourth/CHART.md) · [Interactive reconstruction](fourth/chart.html) · [Four cells](continuation/switches.tsv) · [Candidate completion](third/reference/README.md)

[Strategy from N = 15, 16 and 18](ROUTE.md) · [Completion lemma](maps/GEOMETRY.md) · [All-contact theorem](fourth/later/README.md) · [Sources](SOURCES.md)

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
| **No insertion**, resuming from the 62 above | 1 | [All-contact witnesses](next/strong/additional/README.md) |
| Last all-contact exclusion | **0** | [Degree-eight witness](fourth/later/README.md) |

A record represents a mesh with restrictions on its products. In the weak branch it covers nonempty sets of at most six inserted edges. A record need not be geometrically realizable. The two branches are disjoint as conditions on realizations. The last all-contact case, original strong row 2, is original weak row 264. Only its weak case is still open. The [47-row replay](fourth/core.log), [graph audit](fourth/atlas.log), [five exclusions](fourth/extra/verified.log), [seven more checks](fourth/later/verified.log), [the 27 checks](finish9/records/delta.log) and [the new replay](continuation/replay.log) give the union.

## What changed

The [joint two-face comparison](geometry/README.md) separates the two adjacent triangles according to whether the shared edge is an inserted diagonal. In the inserted state the orientation of a supporting plane gives new polynomial inequalities. The [contact proofs](equilibrium/README.md) and [additional restrictions](continuation/rules/) force 157 additional contacts across the four residual meshes. The [explicit work list](continuation/orbits.tsv.xz) contains 46,221 possible weak sets up to graph automorphisms. These are combinatorial possibilities. Some may fail the geometric conditions.

One formulation of the remaining problem needs only [37 measured pair products](continuation/FORCES.md). Eighteen oriented triangles place twenty points. Equilibrium at two known points determines the other two by a contraction with factor below $.895$. An additional force equation provides a consistency check. This reduction uses a different measurement list from the earlier [41-product construction](fourth/CHART.md).

## Replay on Worldstream

From a clean checkout, choose one of the following entry points. The default inventory uses only the Python standard library. The arithmetic commands require the [replay dependencies](requirements.txt) and assertions enabled. Use a little-endian Linux host with Bash, GNU core utilities, GCC and G++ with C++20 and signed 128-bit integers, LAPACK and BLAS. The full route needs at least 7 GB temporary space. Use the existing Worldstream toolchain and a fresh project directory for compilation.

```bash
export PATH="$HOME/N16/env/py/bin:$PATH"
bash replay.sh --inventory
JOBS=5 bash replay.sh --four
JOBS=6 bash replay.sh --delta
JOBS=6 bash replay.sh --new
JOBS=6 bash replay.sh --checkpoint
JOBS=6 bash replay.sh --full
```

The mathematical assumptions of these entry points differ. See the [replay table](HANDOFF.md#replay-depths). The final target is four open weak families and zero open strong families. The one-day goal for finding and verifying a complete proof is still unestablished. Earlier counts refer to immutable intermediate streams.

The census relies on the bundled plantri 5.8 source. Numerical proposals can vary between platforms. Every accepted bound must pass integer, rational or outward-rounded interval tests. The [census record](verification/README.md), [staged verification record](finish9/records/README.md) and [latest replay](continuation/replay.log) describe what was checked by stage. [Exploratory sources](research/README.md) are kept separately from acceptance.
