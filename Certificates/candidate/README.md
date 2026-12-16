# One labelled comparison for 22 points

Run this command from the `Certificates` directory with Python 3.10 or later.

```sh
python3 -B candidate/replay.py
```

The optional `gmpy2` speeds up the rational computations. The solver is
unnecessary for verification. The checker uses [the integer reference](../local/reference.txt),
[the graph](../local/graph.json), the N18 rational checker and
[one packed witness](whole.xz).

## Statement

Let $P$ denote the row-normalization of the reference. For a unit tuple $X$ put
$t_{ij}=x_i\cdot x_j$, $g(X)=(t_{ij})_{i<j}$ and
$E(X)=\sum_{i<j}(2-2t_{ij})^{-1/2}$. The ordering counts each unordered
pair only once. Put $f(t)=(2-2t)^{-1/2}$. Write $A$ for the 60 edges of the reference graph. Assume
one labelling for which the following conditions hold.

| Pairs | Count | Lower bound | Upper bound |
|---|---:|---:|---:|
| Edges | 60 | .475 | .795 |
| Nonedges with zero common neighbors | 81 | −1 | .115 |
| Nonedges with one or two common neighbors | 90 | −1 | .475 |

No symmetry of $X$ is assumed. The degree-ten calculation proves

$$ E(X)-c\sum_{i<j}(t_{ij}-\tau_{ij})^2
   \ge 185.287535345521810745,\qquad c=1/4000. $$

The checker encloses all 231 normalized products by integer square roots and
verifies $|\tau_{ij}-g(P)_{ij}|<10^{-9}$. It also verifies
$E(P)<185.2875361493075822<U=185.287536150$. Hence for any such tuple
with $E(X)\le U$, the triangle inequality gives

$$
\|g(X)-g(P)\| < \sqrt{4000(U-185.287535345521810745)}+16\cdot10^{-9}
< .056726666 < .0749.
$$

This enters the [local comparison](../local/LOCAL.md). The implication
is conditional on the displayed graph and interval hypotheses. Establishing
those for some labelling of a global minimizer is a separate step.

## Interval reduction

For a nonedge with $r>0$ common neighbors, sum their vectors to obtain $z$.
All products of distinct vectors have upper bound $b=.795$. The edge lower
bound $a=.475$ gives

$$
 (2ra)^2\le ((x_i+x_j)\cdot z)^2
   \le (2+2t_{ij})r(1+(r-1)b).
$$

Thus $t_{ij}\ge 2ra^2/(1+(r-1)b)-1$. This applies to 30 nonedges with
$r=1$ and 60 with $r=2$. The checker reconstructs these rational intervals
and verifies the inclusion of each in its certificate interval.

## Why the exact checker gives a lower bound

The calculation uses the [labelled comparison in §14 of the 18-point proof](../refs/T18/AnalyticArguments/PROOF.md)
and its [exact rational checker](../refs/T18/Certificates/N18/bridge/check16.py).
The script `compact.py` expands the stored orbits to all 231 pairs, 22 roots
and 1,540 triples. Every inequality is checked after expansion. A defect in
a proposed symmetry would simply change the tested polynomials.

For each root $i$, project $x_j$ onto the tangent plane and use a complex
coordinate $\zeta_i(j)$. At order $k$ the positive form is
$\|Y_{ik}^T(\sum_{j\ne i}\zeta_i(j)^k\phi_{ij,k}+\mathbf1_{k=0}\rho_i)\|^2$.
The features are Chebyshev polynomials of the product scaled to its interval,
placed in the slots for $j$ and the constant global slot when present.
The vector $\rho_i$ is one on that global slot and zero elsewhere.
For $u=t_{ij}, v=t_{ih}, w=t_{jh}$ the angular cross term
$Q_k=\Re[(\overline{\zeta_i(j)}\zeta_i(h))^k]$ satisfies
$Q_0=1$, $Q_1=w-uv$ and
$Q_{k+1}=2(w-uv)Q_k-(1-u^2)(1-v^2)Q_{k-1}$. Diagonal terms use
$(1-u^2)^k$. Additional nonnegative forms are
$\sum_{i,j}(Z_\ell)_{ij} P_\ell(t_{ij})$ with $Z_\ell=V_\ell V_\ell^T$,
by the spherical harmonic addition formula.

Each pair has a polynomial share for each third label. On each triple the
checker subtracts twice the sum of the three rooted bilinear forms from the
sum of the three shares. For example, the form at $i$ is
$\sum_k Q_k\phi_{ij,k}^T Y_{ik}Y_{ik}^T\phi_{ih,k}$.
It also subtracts sums of squares weighted by 1, by $1\pm x$ on normalized
axes, or by the Gram determinant $1+2uvw-u^2-v^2-w^2$. The constant
Chebyshev coefficient minus the absolute sum of the others bounds the result
below by $c_T$. For each pair let $K$ be the sum of shares, rooted diagonal
and linear terms, off-diagonal Legendre terms and $+c(t-\tau_{ij})^2$.
With $r=\sqrt{2-2t}$, the checker lower bounds $1-rK$ on an enclosing
chord interval $[r_0,r_1]$ after subtracting two sums of squares weighted
by $1\pm\xi$ in its normalized coordinate. A lower bound $d$ implies
$f(t)\ge K-\epsilon_{ij}$ with $\epsilon_{ij}=\max(0,-d)/r_0$.

Summing restores the positive forms. The final bound is
$\sum_T c_T-\sum_i\|Y_{i0}^T\rho_i\|^2-\sum_\ell\operatorname{tr}Z_\ell-\sum_{i<j}\epsilon_{ij}$.
The factors are stored as integers divided by explicit powers of two. The
discovery solver and any numerical matrix factorizations play no role in
acceptance.

## Optional comparison with no common-count upper bounds

The command below verifies an independent degree-eight certificate. It assumes
the same edge intervals, all nonedges at most $.475$, and the extra condition
$\|g(X)-g(P)\|\le .665$. It requires no special upper bound on nonedges with
zero common neighbors.

```sh
python3 -B candidate/optional/replay.py
```

Align $X$ to $P$ by
orthogonal Procrustes minimization and put $d=X-P$, $M=d^Td$, $D=\operatorname{tr}M$,
$R=P^TP$, $S=P^TX$, $T=S-R$, and $\delta=\|g(X)-g(P)\|$. Thus $S$ is symmetric
positive semidefinite by singular value decomposition. The script `optional/alignment.py`
checks $R\succ\rho I$, $\rho=7.33$, by exact diagonal dominance. Expanding
the Gram difference gives

$$
\begin{aligned}
2\delta^2
 &= 2\operatorname{tr}(MR) + 2\operatorname{tr}((T+M)^2) - \operatorname{tr}(M^2)\\
 &= \operatorname{tr}\big((M+4T/3)^2+2T^2/9+4MS/3+2MR/3\big).
\end{aligned}
$$

The second identity first gives $D\le3\delta^2/\rho$.
The first then gives $\delta^2\ge\rho D-D^2/2$ on the increasing part of
the quadratic. For $\delta\le .665$, this implies
$\sqrt{2D}<.35-10^{-9}$. Since
$|t_{ij}-P_i\cdot P_j|=|d_i\cdot X_j+P_i\cdot d_j|\le\sqrt{2D}$,
the tuple is inside the box of halfwidth $.35$ around the rounded products.
The extra $10^{-9}$ covers the rounding, checked in `check.py`.

With penalty $c=1/12500$, the [second witness](optional/local.xz) gives the
lower bound $185.287536071188567825$ on this box. The same calculation as
above gives Gram radius below $.031387003$.

A separate [frame estimate](FRAME.md) applies to every tuple with
$E\le U$ without any graph assumption.
