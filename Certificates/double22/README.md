# Excluding both insertions on mesh 264

Assume the [two remaining markings](../sparse22/TWO.md) and the upper cut
$U=185.28753615$. This calculation concerns the second marking of
[open.tsv](../sparse22/open.tsv). Its mesh is $T=T_{264}$ and its full
insertion set is $W=\{(3,11),(8,15)\}$. All [58 remaining mesh
edges](../sparse22/common58.txt) are contacts. The proof makes **one split
of a single contact product**, valid because $t_{0,6}\in[.475,.795]$.

| Condition | Witness | Certified energy lower bound, rounded down |
|---|---|---:|
| $t_{0,6}\le .55$ | [lo8.qx](lo8.qx) | 185.2876871715395050 |
| $t_{0,6}\ge .55$ | [hi8.qx](hi8.qx) | 185.2880082220720764 |

The intervals include their common endpoint. Both bounds exceed $U$.
Permuting any competitor in this orbit into the stated representative
preserves the energy and the full marking. No averaging or symmetry of the
point configuration is used.

## Product intervals for a fixed marking

Use $a=.475$, $b=.795$, $r=.515$, $h=.817$, $l=2h^2-1=.334978$. By the
[completion lemma](../maps/GEOMETRY.md), the inserted diagonals use
$[l,a]$, their eight rim sides use $[r,b]$ and other contacts use $[a,b]$.
For a nonmesh pair $e=ij$, count its common neighbors in $T\setminus W$.
The [incidence bounds](../structure/README.md) give upper endpoints
$.115,.435,a$ for counts zero, one and two. For any $k>0$ common neighbors
in $T$, let $d$ be the sum of the $2k$ corresponding spoke lower bounds.
The sum $z$ of these neighbors satisfies
$$
 d^2\le ((x_i+x_j)\cdot z)^2
 \le 2(1+t_{ij}) k(1+(k-1)b).
$$
Use the strongest such lower endpoint for each $k$, and always $-1$.
These intervals are computed before splitting the range at
$.55$. The polynomial bases then use the restricted range on $(0,6)$.

## Additional positive forms for all labels

For each $v$, put $u_i=t_{vi}$ including $u_v=1$, and $G_{ij}=t_{ij}$.
Split each $x_i$ into its scalar component along $x_v$ and its projection
onto the perpendicular plane. Their Gram matrices are
$$
 B_v=(u_i u_j)_{i,j=0}^{21},\qquad
 C_v=(G_{ij}-u_i u_j)_{i,j\ne v}.
$$
Each is positive semidefinite. This gives **44 matrix tests** of orders 22
and 21 across the whole configuration. On a triple with at least two mesh
edges, evaluate the product $u_i u_j$ from its mixed moments. For repeated
labels use the constant or univariate pair moments. On any other triple
allocate one independent occurrence per center and **reuse it in both
matrices**. Its absolute value is at most one. This needs no higher-degree
moments on distant triples.

## Remaining comparisons and exact verification

The [verifier](verify.py) reconstructs the following other tests from the
graph and the intervals.

* Normalize each pair to $[-1,1]$ in a Chebyshev basis. Use the
  [pair-energy minorant](../next/candidate/README.md) through degree 19,
  charging the absolute values of coefficients 18 and 19 as losses so
  only moments through degree 17 remain. Use both endpoint weights on
  univariate polynomials through degree eight, and Legendre matrices of
  degrees one through nine. The inherited degree-ten Legendre check
  receives a zero factor.
* For every triple with at least two mesh edges use the degree-eight
  [triple and rooted tests](../next/candidate/README.md). The root
  features have the mesh neighbors as endpoints. On faces apply the
  height determinant and the [angular supports](../third/CONDITIONAL.md)
  in the unique prescribed state. The signed angle sums for the
  Delaunay choice occur only at the two inserted diagonals.
* On every edge and its two opposite vertices use the
  [four-label determinant, sign, scalar and cross-product forms, and
  endpoint-weighted vector tests](../third/FOUR.md). Share degree-four
  moments with the faces, and moments through degree two with the
  remaining triples. At the two inserted diagonals also use the
  [supporting-plane and diagonal tests](../geometry/README.md) on the
  whole measure since these insertions are fixed.

The supplied integer matrices $Y$ have scale $2^{30}$. Subtract each
positive form contracted against $YY^T/2^{60}$ from the energy minorant.
Eliminate one coefficient on each four-point patch by its identically
zero Gram determinant. For the resulting affine form
$B+\sum c_jm_j$, every free $m_j$ has absolute value at most one. The
verifier requires $B-\sum|c_j|>U$ using rational arithmetic after the
inherited angular enclosures are checked. The comparison is pointwise.

From the `Certificates` directory on Worldstream with the [replay
environment](../README.md) active, run

```bash
python3 -Bu double22/verify.py
```

This checks both witnesses, their coverage and the hypothesis taken from
the two-marking checkpoint. Passing witness paths individually checks just
the requested inequalities. The proposal programs have no role in
verification. To make new proposals, use a fresh working copy with the
extra search dependencies and run, for example,

```bash
export D=8 CUT=0,6,-550 BITS=30
bash double22/start.sh trial
(cd scratch && python3 -Bu ../double22/pack.py trial)
python3 -Bu double22/verify.py scratch/trial.qx
```

Use a positive last integer for the upper half. The numerical search may
vary with the machine and solver trajectory.
