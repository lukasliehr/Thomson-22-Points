# A pair with exactly one common neighbor

This additional test uses the same $U=185.28753615$ and the verified upper product bound $b=0.795$. Join pairs at $\theta=0.475$. The witnesses exclude **exactly one** common neighbor on the closed interval $[0.435,0.515]$ via the bands checked by `replay.py`. Together with the zero-neighbor exclusion, every pair on these bands has at least two common neighbors. This last assertion also holds at any lower threshold, including $0.47$.

The formulas follow the marked and unmarked inequalities in §§3–5 of the N18 argument. Use $N=22$, $M=20$, $C=\binom{22}3=1540$, $K=15$. All numerical witness entries except the metadata are integers divided by $2^{52}$. Let $B_k(u)$ be the column of $T_0,\ldots,T_{K-k}$ evaluated at $(400u+41)/359$, and $F$ the linear combination of $T_0,\ldots,T_{14}$ with weights `force` at the same argument. In block $k$, let $G_k$ be the leading square of size $16-k$. Each whole block is checked positive definite by rational elimination. The 16 Legendre weights $\ell_j$ are nonnegative. Let $b_0,\tau$ denote `bound` and `tau`. We check $Cb_0>U$.

## Ordinary triangles

Use the tangent coordinates and $Q_k$ of the crossing proof. At a root $x$ put $p_{xk}(y)=B_k(x\cdot y)\zeta_x(y)^k$, $S_{xk}=\sum_{y\ne x}p_{xk}(y)$, $R_{xk}=S_{xk}^*G_k S_{xk}$. For a triangle with products $u,v,w$ define
$$
\begin{aligned}
L(u,v,w)={}&-b_0-\tau+\sum_{\rm cyc}\bigg[
 \frac{f(u)}M-\sum_{j=1}^{16}\ell_j\left(\frac{2P_j(u)}M+\frac N{3C}\right)
 -\frac2M(1-u^2)f'(u)F(u)\\
 &-(w-uv)(f'(u)F(v)+f'(v)F(u))\\
 &-2\sum_{k=0}^K\left(Q_k B_k(u)^TG_k B_k(v)
 +\frac{(1-u^2)^k}{M}B_k(u)^TG_k B_k(u)\right)\bigg].
\end{aligned}
$$
Each pair occurs in $M$ triangles. By stationarity and the angular expansion,
$$
 E-Cb_0=C\tau+\sum_{\triangle} L+\sum_{x,k}R_{xk}
 +\sum_{j=1}^{16}\ell_j\sum_{x,y}P_j(x\cdot y).
$$
The final term is nonnegative.

## Marked triangles

Fix a pair $A,B$ of product $t$ with exactly one common neighbor. At each anchor choose the first tangent coordinate toward the other anchor and the same unit normal $n$ as second axis. Choose its sign so the common neighbor has nonnegative normal coordinate. For any third point $z$ let $a=A\cdot z$, $b'=B\cdot z$, $s=n\cdot z$. Then
$$
 \zeta_A(z)=(b'-ta)/\sqrt{1-t^2}+is,\quad
 \zeta_B(z)=(a-tb')/\sqrt{1-t^2}+is,\quad
 (1-t^2)s^2=\Delta=1+2ab't-a^2-b'^2-t^2.
$$
At a witness endpoint $t_0$ take $d$ to be $(1-t_0^2)^{-1/2}$ rounded down to 15 decimals. Multiply the extra rows and columns in each block $k$ by $(d\sqrt{1-t^2})^k$ by congruence. Let $c_k,e_k$ be the adjoining columns and $h_k$ the trace of the trailing block, all after this operation. At $k=0$ there is just one extra column and $e_0=0$. Define $J_k(p)=c_k^T\Re p+e_k^T\Im p$. Positivity on the real and imaginary parts with additional coordinates $(-1,0)$ and $(0,-1)$ gives $R_{xk}\ge2J_k(S_{xk})-h_k$. At order zero use just the real part.

Write $o,v,q$ for `opening`, `normal` and `charge`. The marked slack for each third point is
$$
\begin{aligned}
L_*={}&L(a,b',t)+C\tau/M\\
 &+\sum_k\left(2J_k(p_{Ak}(z)+p_{Bk}(z))
  +\frac{4(1-t^2)^{k/2}c_k^TB_k(t)-2h_k}{M}\right)\\
 &+o\left((b'-ta)f'(a)+(a-tb')f'(b')+(1+t)f(t)/M\right)\\
 &+v d\sqrt{1-t^2}\,s(f'(a)+f'(b'))
  +q(\mathbf1_{a,b'\ge\theta}-1/M).
\end{aligned}
$$
The endpoints are $0.435,0.475,0.515$. The last three terms sum to zero by stationarity at the anchors and the assumed common-neighbor count. The factor four includes both mutual anchor contributions. Thus $E-Cb_0$ is at least the sum of ordinary $L$ on the unmarked triangles and $L_*$ on the $M$ marked ones. On a closed band the endpoint inequalities are combined with nonnegative weights linear in $t$, each one at its own endpoint and zero at the other. The weights are fixed throughout the sum. The ordinary slack is checked separately at both endpoints. For a common point use $a,b'\ge\theta$ and $s\ge0$. Every other point may be checked with $a\le\theta$ by symmetry, and either sign of $s$. Shared boundaries are covered.

## Exact arithmetic

`polynomial.py` expands $2^{52}(r_1r_2r_3)^3L$ in the three centered chord variables $r_i=(33+17x_i)/25$, $x_i\in[-1,1]$. This covers $[\sqrt{0.41},2]$. It floors each rational coefficient. The checker subtracts the number of terms from the constant. `verify.cpp` uses symmetry to order the chords, prunes by outward interval bounds for $\Delta$ or the chord limits, and bounds the polynomial by its constant minus the absolute sum of the other coefficients, omitting positive even monomials. Each half-interval substitution floors every contribution and deducts its potential error of one unit. Dropped coefficients are charged by absolute value. A depth limit causes failure.

The initial coefficient 1-norm is below $2^{97}$. Exact half substitutions are nonexpanding. At each level fewer than $2^{24}$ contributions are rounded, so including deductions the norm remains below $2^{98}$ through 71 levels. To form $\lfloor z\binom ij/2^i\rfloor$ with $i\le63$, the code divides $z$ first into a floor quotient and a nonnegative remainder. The quotient times the binomial is bounded by $|z|+2^{63}$ and the remainder product is below $2^{126}$. The signed 128-bit operations fit. Each side is split at most 24 times.

In `marked.py` the rescaled angular powers use $b'-ta+i\sigma\sqrt\Delta$ and $a-tb'+i\sigma\sqrt\Delta$. After clearing the positive cubed chords the expression is $P+\sigma Q\sqrt\Delta$. The checker converts the first two variables exactly to Bernstein coefficients. In the centered third variable it takes degree-four Bernstein layers and bounds the tail by the absolute sum of its coefficients. It rounds $P,\sigma Q$ downward and $\Delta$ in both directions. The integer checker `marked.cpp` uses directed midpoint subdivision. On $z=\sqrt\Delta\in[l,h]$,
$$
 (\Delta+lh)/(l+h)\le z\le (\Delta+(l+h)^2/4)/(l+h).
$$
Split $\sigma Qz=(\sigma Q-v)z+vz$ for a constant $v$. Bound the first term coefficient by coefficient using $l,h$, the second by the appropriate displayed inequality. Every square-root endpoint is checked by exact integer comparisons and the upper endpoint is rounded strictly up. The input magnitudes for $P,Q$ are at most $2^{57}$ and those of $\Delta$ at most $2^{34}$ at scale $2^{30}$. The square-root endpoints are at most $2^{32}+1$. The cleared products have combined magnitude below $2^{126}$. An unresolved leaf fails the test.
