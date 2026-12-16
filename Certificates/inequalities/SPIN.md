# Cubic tensors on selected directed pairs

The checked [degree-eight comparison](proofs/spin8.qx) gives $E \ge 185.2786405966293414$ on the residual branch of mesh 12279. The [arithmetic record](logs/spin8.check) uses the first two labelled exclusions.

After the [two labelled exclusions](README.md), take the sixteen remaining eligible edges on row 12279, in both directions. Use the same orbit distribution as in the [second product calculation](GLOBAL.md). The following additional Gram tests use cubic polynomials of the point coordinates. Each matrix is reduced by the same real characters of the graph group.

## The vectors

Write $s=x_i$, $t=x_j$ for a directed pair $(i,j)$, $u=s\cdot t$ and $v=s\times t$. Take the following three collections.

1. The vector $u s$.
2. The symmetric matrix $(s v^T+v s^T)/2$.
3. The trace-free part of the symmetric tensor $\operatorname{sym}(s\otimes s\otimes t)$. Here symmetrization is an average. Explicitly, with $p=t+2us$, take
   $$
   T_{abc}=\frac{s_a s_b t_c+s_a t_b s_c+t_a s_b s_c}{3}
      -\frac{\delta_{ab}p_c+\delta_{ac}p_b+\delta_{bc}p_a}{15}.
   $$

Include the diagonal pairs $i=j$ in collections 1 and 3. The second collection vanishes there. For each collection use its ordinary Euclidean inner product, summing over all entries in the matrix or tensor case.

## The identities

To compute the entry between $(i,j)$ and $(k,l)$ put $t_{ab}=x_a\cdot x_b$ and

$$
\begin{aligned}
 A &= t_{ik}^2t_{jl}, & B &= t_{ik}t_{il}t_{jk}, & C &= t_{ij}t_{kl}t_{ik},\\
 D &= t_{ij}t_{il}, & E &= t_{kl}t_{jk}, & F &= t_{jl}.
\end{aligned}
$$

The three inner products are respectively

$$
 C,\qquad (2A-2B-C+D+E-F)/2,
 \qquad(5A+10B-4C-2D-2E-F)/15 .
$$

Indeed the second product is half the sum of $A-B$ and the product of the two determinants $\det(x_i,x_j,x_k)\det(x_k,x_l,x_i)$. Expanding the determinant of their mixed Gram matrix gives $A-B-C+D+E-F$ for the latter. In the third product the symmetrized terms give $(A+2B)/3$. The removed trace part contributes $(F+2D+2E+4C)/15$. All three identities hold when labels coincide.

## Sharing the cubic moments

Use the [previous second moments](GLOBAL.md) and the existing pure and triple moments for products with repeated labels. When a product of three pair coordinates has four distinct labels, use one variable for its expectation per orbit, remembering multiplicities in the unordered list of its three factors. All these expectations have absolute value at most one.

In a four-label patch already using one of these moments, a total-degree-three monomial in the full normalized pair coordinates can be evaluated from the same cubic moments, second moments and first moments. Expand $z=(t-m)/r$ and $T_2(z)=2z^2-1$ directly. A monomial supported on four labels with total degree three never needs a higher univariate degree. The rule applies to unconditional moments. Partial moments on an insertion retain their own variables.

Because each polynomial matrix is a Gram matrix before expectation, subtracting its contraction with a positive factor is valid on every realization. The [exact reader](check_spin.py) evaluates these formulas in rational arithmetic and uses the same final charge by absolute value as in the second product calculation.

## Verification and optional discovery

The applicable branch is all of row 12279 after the original [continuation restrictions](../continuation/restrictions.json) and the two labelled exclusions for $(0,2)$ and $(0,3)$. This calculation does not require the separate $(3,9)$ exclusion. From the `Certificates` directory in the [Worldstream environment](../README.md) replay the [witness](proofs/spin8.qx) with

```bash
python3 -B inequalities/check_spin.py inequalities/proofs/spin8.qx
```

This command checks both prerequisite singleton comparisons first. The numerical search and export are separate optional steps. A search ending below the ceiling normally exits with code 3 and leaves a numerical iterate in the trial directory.

```bash
export OUT=$(mktemp -d)
SPINS=123 D=8 bash inequalities/probe.sh 12279 spin8 || test "$?" -eq 3
SCRIPT=pack_global BITS=36 D=8 SPINS=123 bash inequalities/probe.sh 12279 spin8
python3 -B inequalities/check_spin.py "$OUT/spin8.qx"
```
