# Energy near a change of diagonal

This independent local result applies to both markings of [row 264](../sparse22/TWO.md). It uses the geometry at a **single** quadrilateral and leaves the other 18 points unrestricted. The full graph proof can omit this comparison.

Normalize each row of [center.txt](center.txt) to length one to obtain $P$. For a unit tuple $Y$ with these labels, put
$$
D=\min_{O\in O(3)}\|YO-P\|_F^2,\qquad
\delta^2=\sum_{i<j}(Y_i\cdot Y_j-P_i\cdot P_j)^2.
$$
Assume $Y_8\cdot Y_{15}\le .475$. Assume the plane of $Y_8,Y_{15},Y_7$ has a unit normal $n$ and a positive height $h$ with $n\cdot Y_{16}\le h$. This is the direction of support required for diagonal $B$ in the [geometric completion](../maps/GEOMETRY.md).

**If $\sqrt{D}\le .34$ or $\delta\le .916$, then $E(Y)>185.287614$.** In particular every putative competitor at $U=185.28753615$ must violate both radius bounds. The result requires neither equilibrium nor strictness of the plane inequality.

Reproduce the [verification record](replay.log) by running **python3 -B cell22/check.py** from the `Certificates` directory on Worldstream. The [checker](check.py) requires python-flint and a C++20 compiler supporting signed 128-bit integers on a little-endian system. It reads only the displayed center and [integer factors](factors.xz) as proof data.

## Alignment and supporting plane

Align $Y$ by orthogonal Procrustes so $P^TY$ is symmetric positive semidefinite. Write $d=Y-P$, $M=d^Td$, $C=P^TP$, and $A=P^Td$. In particular $\sum P_i\times d_i=0$. Expanding as in the [candidate comparison](../local/LOCAL.md) gives
$$
\begin{aligned}
\delta^2&=\operatorname{tr}(CM)+\|A+M\|_F^2-\|M\|_F^2/2\\
&=\|M+\sqrt2 A\|_F^2/2+\operatorname{tr}((C+(2-\sqrt2)A)M).
\end{aligned}
$$
The Arb check proves $C\succ \rho I$ for $\rho=7.3179$. Since $A\succeq -C$, these expressions give the two lower bounds $\rho D-D^2/2$ and $\rho D/3$. The former increases through $D=\rho$ and the latter suffices above that value. Thus $\delta\le .916$ implies $D\le r^2$ for $r=.34$.

Put $F(Y)=\det(Y_8-Y_{16},Y_{15}-Y_{16},Y_7-Y_{16})$. The matrix of rows $P_8,P_{15},P_7$ has positive determinant and least singular value greater than $r$. Consequently its orientation is preserved under the displacement of norm at most $r$. In these aligned coordinates
$$
F(Y)=\det(Y_8,Y_{15},Y_7)(1-n\cdot Y_{16}/h)\ge0.
$$
Use the linear form
$$
v(d)=\frac{P_8\cdot d_{15}+P_{15}\cdot d_8}
{.475-P_8\cdot P_{15}+r^2/2}.
$$
Its denominator is positive and $v(d)\le1$ by the bound on $Y_8\cdot Y_{15}$ and $-d_8\cdot d_{15}\le r^2/2$. We can therefore subtract $\lambda(1-v(d))F(Y)$ from the energy, where $\lambda=.11841879714576552$. This linear dependence of the multiplier on the displacement strengthens the quadratic terms.

The center was chosen numerically by minimizing energy subject to coplanarity near a trial moment solution, and $\lambda$ was estimated from the constrained gradient. The proof checks the actual residuals of the stored data. Exact coplanarity and exact constrained stationarity are unnecessary.

## A quartic lower bound for each pair

Fix a pair $i,j$, write $t=P_i\cdot P_j$, $b=(2-2t)^{-1/2}$, and define
$$
a=b^2(P_i\cdot d_j+P_j\cdot d_i),\qquad q=b^2 d_i\cdot d_j,\qquad z=a+q .
$$
The following lower bound applies after division by $b$.
$$
\begin{aligned}
(1-2z)^{-1/2}\ \ge\ p(a,q)
={}&1+z+\tfrac32a^2+3aq+\tfrac52 a^3\\
 &+.62q^2+4.96a^2q+1.99a^4.
\end{aligned}
$$
The proof uses the dependence between the linear and quadratic changes. Put $T=.732$, $\beta=b^2(\|d_i\|^2+\|d_j\|^2)/2$, $B_0=r^2/(4(1-T))$, $K=(1+T)/(1-T)$. The checker proves $t<T$, so $|q|\le\beta\le B_0$. Collisions have infinite energy and can be dropped, hence $z<1/2$. We have $|a|\le b^2\sqrt{2}r<1$ and $a+B_0\le z+2B_0<1$. Apply Cauchy–Schwarz to the sum and difference of the two rows, using $P_i\cdot d_i=-\|d_i\|^2/2$. This gives
$$
(a+\beta)^2\le2(\beta-q),\qquad
(a-\beta)^2\le2K(\beta+q).
$$
Replacing $\beta$ by $B_0$ preserves both inequalities because their slacks increase up to $B_0$.

The [rational Bernstein test](envelope.py) starts at $[-1,1]^2$. It checks $1-(1-2z)p(a,q)^2\ge0$, excluding rectangles proved infeasible by either slack. Tensor Bernstein coefficients are subdivided by de Casteljau halving. On the central square $|a|,|q|\le e=1/256$ a direct estimate handles the zero at the origin. The fifth-order Taylor polynomial in $z$ is a lower bound by the positive sixth derivative. Its last two terms sum to at least $wz^4$ with $w=35/8-(63/8)2e$. Use
$$
z^4\ge a^4+4a^3q\ge (1-2e)a^4-2e q^2 .
$$
The difference from $p$ is bounded below by
$$
(3/2-.62-10e-2ew)q^2+(7.5-4.96)a^2q+
\big(w(1-2e)-1.99\big)a^4 .
$$
The corresponding two-by-two matrix is positive definite.

## The polynomial tested

Write $x=d/r$, $S=\|x\|^2\le1$. Expand $\sum b\,p(a,q)-\lambda(1-v(d))F(P+d)$ and collect terms. Let $E_0=E(P)-\lambda F(P)$ and $g$ be the ordinary linear coefficient in $d$ before including $\lambda F(P)v(d)$. Replace each radial component $(P_i\cdot g_i)P_i\cdot d_i$ by $-(P_i\cdot g_i)\|d_i\|^2/2$. The remaining linear term, including $\lambda F(P)v(d)$, is bounded in absolute value by $10^{-6}$ by Arb. Write $r^2 Q(x)$ for all terms of degrees two through four, including the radial replacements and the zero term $2r^2\|\sum_i P_i\times x_i\|^2$.

Put $\eta=(E_0-U-10^{-6})/r^2$, $\epsilon=.0007$. The checker constructs
$$
R(x)=Q(x)+(\eta-\epsilon)S-\epsilon S^2,\qquad
E(Y)-U\ge r^2\big(R(x)+\eta(1-S)+\epsilon(S+S^2)\big).
$$
For $\eta>\epsilon$ it suffices to prove $R(x)\ge-\tau S$ with $r^2(\epsilon-\tau)>185.287614-U$.

## Integer verification of the squares

Take the 2,277 entries of $\phi$ to be the 66 coordinates of $x$ followed by $x_i x_j$ for $0\le j\le i<66$ in increasing $(i,j)$ order. Let the 22 rows of $L_0$ satisfy $(L_0\phi)_i=P_i\cdot x_i+r\|x_i\|^2/2=0$, with $x_i$ here the three-vector at vertex $i$. The stored matrices give the following approximation to $R$.
$$
\|B\phi\|^2+(1-S)\|Hx\|^2+2(L\phi)^T(N\phi).
$$
All entries in the XZ file are signed 32-bit little-endian integers. In order they are the upper triangles, by rows, of $B,H$ of orders 2,277 and 66 with unit $2^{-27}$, then the full rows of $L,N$ of size $22\times2277$ with units $2^{-29}$ and $2^{-25}$ respectively. The third term is bounded in absolute value by $4\|L-L_0\|_F\|N\|_F S$ since $\|\phi\|^2\le S+S^2$. The first two terms are nonnegative.

The [integer expansion](squares.cpp) uses scale $2^{54}$ throughout. It checks column norms before the signed 64-bit dot products and uses signed 128-bit arithmetic to aggregate symmetric coefficients. Every target coefficient is enclosed by Arb and rounded with error less than one unit. For each of the three degrees take the Euclidean norm of the absolute coefficient errors, adding one unit per coefficient first. This bounds the polynomial error divided by $S$ since the squared norm of the monomials at degree $j$ is at most $S^j\le S^2$. The sum of the three norms and the sphere charge gives $\tau<.000024$. The comparison thus holds on the entire claimed neighborhood.
