# The 22-point Thomson problem

**Global optimality and uniqueness remain open.** As of 16 December 2026 the computer-assisted reduction leaves **nine weak families and no all-contact cases**. The tetrahedral candidate is locally unique. A noncongruent global minimizer must have **one to six quadrilaterals** in the threshold graph. Its completed triangulation must occur in the [nine-row stream](finish9/weak.g6).

**[Start a new session with the handoff](HANDOFF.md)** · [Current proof and remaining cases](finish9/README.md) · [Trial results](finish9/attempts.tsv) · [Verification record](finish9/records/README.md)

The [current energy bounds](finish9/README.md#bounds-and-search-data) for 22 unit vectors are

$$
185.2555728023 < E_{22} < 185.28753615.
$$

The [remaining original row IDs](finish9/weak.txt) are **262, 264, 454, 455, 5997, 10154, 12272, 12279 and 12280**. Mesh 264 is settled with all contacts present. Its weak case is still open.

[Four-point inequalities](third/FOUR.md) · [Common coordinates](fourth/CHART.md) · [Interactive reconstruction](fourth/chart.html) · [Single template](finish9/template.tsv) · [Candidate completion](third/reference/README.md)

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
| 27 further four-point comparisons | **9** | [Exact arithmetic and floors](finish9/records/delta.log) |
| **No insertion**, resuming from the 62 above | 1 | [All-contact witnesses](next/strong/additional/README.md) |
| Last all-contact exclusion | **0** | [Degree-eight witness](fourth/later/README.md) |

A record represents a mesh with restrictions on its products. In the weak branch it covers nonempty sets of at most six inserted edges. A record need not be geometrically realizable. The two branches are disjoint as conditions on realizations. The last all-contact case, original strong row 2, is original weak row 264. Only its weak case is still open. The [47-row replay](fourth/core.log), [graph audit](fourth/atlas.log), [five exclusions](fourth/extra/verified.log), [seven more checks](fourth/later/verified.log) and [the final 27 checks](finish9/records/delta.log) give the union.

## What changed

Across an edge, the [Gram matrices of the four positions and the six cross products](third/FOUR.md) constrain the joint distribution of the six pair products through degree four. Four classes of edge moments distinguish inserted edges and the number of lost contact neighbors. The [conditional angle tests](third/CONDITIONAL.md) retain which side is weak. These comparisons remove most of the previous residuals. Every remaining completed triangulation has [at most one degree-four vertex and at most one degree-seven vertex](fourth/extra/README.md#degree-theorem). If both occur they are adjacent. Every other vertex has degree five or six.

The nine remaining meshes and the candidate are obtainable from [a single template](finish9/README.md#one-template-for-all-ten-possibilities) by at most two diagonal replacements. They share 54 edges and 28 faces after relabelling. An [analytic coordinate system](fourth/CHART.md) with 41 pair products also covers all of them. The [handoff](HANDOFF.md) explains which labels to use for its certified neighborhood.

## Replay on Worldstream

From a clean checkout, choose one of the following entry points. The default inventory uses only the Python standard library. The arithmetic commands require the [replay dependencies](requirements.txt) and assertions enabled. Use a little-endian Linux host with Bash, GNU core utilities, GCC and G++ with C++20 and signed 128-bit integers, LAPACK and BLAS. The full route needs at least 7 GB temporary space. Use the existing Worldstream toolchain and a fresh project directory for compilation.

```bash
export PATH="$HOME/N16/env/py/bin:$PATH"
bash replay.sh --inventory
JOBS=6 bash replay.sh --delta
JOBS=6 bash replay.sh --new
JOBS=6 bash replay.sh --checkpoint
JOBS=6 bash replay.sh --full
```

The mathematical assumptions of these entry points differ. See the [replay table](HANDOFF.md#working-on-worldstream). The final target is nine open weak families and zero open strong families. The one-day goal for finding and verifying a complete proof is still unestablished. Earlier counts refer to immutable intermediate streams.

The census relies on the bundled plantri 5.8 source. Numerical proposals can vary between platforms. Every accepted bound must pass integer, rational or outward-rounded interval tests. The [census record](verification/README.md) and [latest verification record](finish9/records/README.md) describe what was checked by stage. [Exploratory sources](research/README.md) are kept separately from acceptance.
