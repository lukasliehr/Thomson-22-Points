# Labelled moment comparison for arbitrary weak mesh families

This extends the [reference-mesh calculation](../candidate/README.md) to
rows of the original [16,060-row weak list](../../families/weak-open.g6).
All row numbers are zero-based in that list, even when the input stream
is a smaller subset. One passing witness excludes **all** permitted
nonempty weak sets on its mesh. No symmetry of the point tuple is assumed.

## Verified exclusions

The table gives lower bounds after all rational rounding losses.
Each exceeds the trial ceiling $185.287536150$.

| Original row | Group order | Degree and profile | Lower bound |
|---:|---:|---|---:|
| [1556](proofs/1556.xz) | 2 | 6, focus | 185.2883517337476825 |
| [6003](proofs/6003.xz) | 6 | 6, full | 185.2922421569312507 |
| [6671](proofs/6671.xz) | 16 | 10, full | 185.2884400567586338 |
| [6676](proofs/6676.xz) | 4 | 8, blend | 185.2901767402478210 |
| [11323](proofs/11323.xz) | 20 | 10, full | 185.2881711136906692 |
| [15603](proofs/15603.xz) | 4 | 8, blend | 185.2885629545135445 |

Row 11323 is the [second numerical structure](../../finish/final-profile.log).
The certificate covers all allowed weak-edge assignments on this
triangulation. All six displayed witnesses also pass with an empty
weak set by the scalar test below. A further witness for 7038 was redundant
after the deeper marking trees and is omitted from the distribution.
The [last stage](../last.log) uses these six proofs on the 166 rows
after all product cuts. The [result](../weak.txt) has 160 rows.

## Replay

From the `Certificates` directory run

```sh
python3 -B next/hybrid/replay.py --input next/cells/after.txt --out trial-residual
```

The command accepts an index list or the corresponding graph6 file.
With no input argument it starts from the original list. It verifies
the original digest and all matching certificates in `proofs/`, preserving
the order of the other rows in `left.txt` and `left.g6`. A malformed
matching certificate fails replay. With `--require-all`, a missing file
also fails. To check a single witness directly, use e.g.

```sh
python3 -B next/hybrid/check.py next/hybrid/proofs/6003.xz 6003
```

To check [all stored rows](included.txt), including any outside the
current residual, run

```sh
python3 -B next/hybrid/replay.py --input next/hybrid/included.txt --require-all --jobs 2
```

Use Python 3.10 or later and gmpy2. If the optional angle extension is
present in a certificate, NumPy and python-flint are also required.

## Why this applies to a whole family

Start with the [mesh completion](../../maps/GEOMETRY.md) of a global
minimizer and suppose the completed graph $T$ has the displayed labelled
adjacency matrix. The true contact graph contains the strong edges of
$T$. Put $a=.475$, $b=.795$, $l=.334978$, $r=.515$, $h=.817$. An edge can
be weak only if both endpoints have completed degree above four. These
eligible edges get product interval $[l,b]$. All other edges get $[a,b]$.

Write $C$ for the common neighbors of a mesh nonedge $ij$. The
[marked bounds](../../structure/README.md) give upper endpoints
$.115$ for $|C|=0$, $.435$ for $|C|=1$, and $a$ otherwise,
since completion only adds neighbors. For any $k$ members of $C$, let
$d$ be the sum of the $2k$ known lower edge endpoints on their paths from
$i$ to $j$. Their vector sum $z$ satisfies

$$d^2\le ((x_i+x_j)\cdot z)^2\le(2+2t_{ij})k(1+(k-1)b).$$

Use the largest available $d$ for each $k$. A path through a vertex of
degree at most five has at least one strong edge, giving $d\ge l+a$
for that path. If two common neighbors are adjacent, their two incident
edges at each of $i,j$ lie on a facial triangle. Thus their sum at each
end is at least $\min(2a,l+r)=l+r$. This supplies an additional lower
bound $(l+r)^2/(1+b)-1$. The argument works with more than two common
neighbors and does not presume they are adjacent.

The decoder reconstructs automorphisms by trying the images of one
oriented triangular face and propagating across mesh edges with exactly
two common neighbors. The checker verifies each adjacency permutation
and group closure. Any verified subgroup suffices. Average the feasible
point tuple and all edge flags under simultaneous relabelling by the
group, meaning the uniform distribution on the images. Every true
energy is unchanged. The resulting moments are invariant, and each
root or triple inequality is tested on its expectation. No coordinates
of a competing tuple are identified by symmetry.

The [reference derivation](../candidate/README.md) gives the root,
Legendre and interval moment matrices, conditional face moments, shifted
face determinants, [Delaunay constraints](CUT.md), pair minorants and
arithmetic checks. Here the weak probabilities $m_e$ satisfy
$1\le\sum_e m_e\le6$ across all individual eligible edges, together
with $\sum_{e\ni i}m_e\le\deg_T(i)-4$. There is no prescribed first
occupied orbit. If only selected vertex representatives or endpoint
features are used, each retained matrix is still a Gram matrix. All
coefficients are reconstructed in rational arithmetic and every
remaining affine term is bounded using the absolute moment bound one.
Acceptance requires a strict energy lower bound above $185.287536150$.

## Numerical proposal search

Build the two discovery kernels on a compute host with C++17, NumPy,
SciPy and gmpy2, then run e.g.

```sh
cd next/hybrid
bash build.sh
python3 -B solve.py --rows 6003 11323 --test 6 8 10 --jobs 1 --cap 6144
```

The alternative `--input` takes the same subset formats as replay.
Each worker uses one BLAS thread. The per-worker address-space cap
is in MiB. An oversized or unsuccessful solve leaves its row unresolved.
Successful proof files are placed in `proofs/` only after a separate
exact verification. Existing certificates are rechecked. The rows,
test sequence, worker count and cap can be chosen independently.

With no explicit tests the solver tries `4:auto` then `6:auto`.
The automatic profile uses the [column estimates](PERFORMANCE.md) and
the `--core-limit` parameter, default 14,000. It selects a basis that
fits the shared-column budget, with vertex subsampling where needed.
The separate memory cap still applies. An explicit profile bypasses
the column budget.

For a degree $D=2d$ block at order $k$, the endpoint radial degrees $p$
run up to $d-k$. The profiles preserve all features on incident edges.
They select progressively smaller principal submatrices on nonedges.

| Profile | Other retained features |
|---|---|
| `full` | All |
| `near` | All if at least one common neighbor |
| `wedge` | All if at least two common neighbors |
| `trim` | All if at least two common neighbors, otherwise $k+p\le2$ |
| `focus` | $k+p\le1$, plus all features at a root of degree four or seven on a pair with at least two common neighbors |
| `blend` | All if at least two common neighbors, otherwise $k+p\le1$ |
| `low` | $k+p\le2$ |
| `thin` | $k+p\le1$ |
| `spokes` | None |

For example, `--test 4:wedge 6:thin@16 6:full` first tries degree
four with the wedge restriction. A suffix `@16` keeps at most 16 root
representatives, prioritizing degree defects and then label order.
The other positivity and geometric constraints remain in force.
`python3 -B pilot.py 257 6 thin@16 2` measures setup and two iterations.
`size.py` counts possible shared columns on the asymmetric meshes.
The dense matrix in the numerical iteration has one row per shared
column. This gives a useful time and memory comparison across profiles.

The numerical model and kernels are derived from the [candidate
search](../candidate/search/README.md), which gives the earlier source
attributions. Neither solver accuracy nor convergence is an assumption
of the replay.

## Coverage at zero insertions

The first scalar test is $\sum_e m_e-1\ge0$. If its dyadic scalar
coefficient is $q$, replacing that test by $\sum_e m_e\ge0$ loses exactly
$q$ in the certified bound and changes no nonconstant coefficient.
When this second bound also exceeds the cutoff the checker reports it.
It covers the all-contact case on this same completed graph provided
the preceding geometric assumptions hold there too. Replay subtracts
only rows of the supplied weak stream.

## Optional angular search

For degrees four, six or eight, appending `:angle` to an explicit profile
adds the full angle sum at each root orbit. For example, `8:full:angle`
uses this option. [anglecheck.py](anglecheck.py) implements the
[directed residual test](../candidate/optional/README.md) with the
prices, approximants and proposed losses of the particular witness.
For degree $D$ it uses polynomial degrees $D$ and $D+3$ in the Bernstein
tests, internal scales $2^{28}$ and $2^{12}$, and requires absolute
integer coefficients below $2^{31}$ before subdivision. Each substitution
has integer column sums at most $2^{11}$ before division. A center
evaluation multiplies the scale by at most $2^{24}$. The three integer
array terms in the derivative numerator have combined absolute value
below $2^{61}$. Numerical fitting and sampling only propose polynomial
prices and errors, and every error must pass the independent check.

The optional compression command
`python3 -B quantize.py SOURCE DEST ROW BITS` rounds the factors of an
existing certificate and replaces the destination only after a successful
exact check.
