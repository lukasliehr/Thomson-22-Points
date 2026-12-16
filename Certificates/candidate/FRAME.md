# Uniform frame bound for 22 points

Write $Y$ for the matrix of unit rows and $G=YY^T$. Put $U=185.287536150$.
For any tuple with energy at most $U$,

$$6.85I\prec Y^TY\prec 7.82I.$$

Run `python3 -B frame_bound.py`. The proof uses exact rational arithmetic and
also works before imposing any separation or graph constraints.

Let $h(t)=\sum_{j=0}^{13} h_j P_j(t)$ with coefficients given by the list
`A` divided by $10^{10}$ and $P_j(1)=1$. All coefficients are nonnegative.
The script verifies

$$1-2s h(1-2s^2)\ge 0 \quad (0\le s\le1)$$

by the Legendre recurrence followed by conversion to Bernstein coefficients
and exact midpoint subdivision. This gives $h(t)\le (2-2t)^{-1/2}$ by taking
$s$ to be half the chord. The spherical harmonic addition formula yields
$\sum_{i,j} P_k(G_{ij})\ge0$ for every $k$. Keep the term of degree 2,
using $P_2(t)=(3t^2-1)/2$ and $\operatorname{tr}(Y^TY)=22$, to obtain

$$
 E\ge B+\frac{3h_2}4\|Y^TY-(22/3)I\|_F^2,
 \qquad B=231 h_0-11\sum_{j=1}^{13}h_j=185.1746742967.
$$

If the three eigenvalue deviations from $22/3$ are $a,b,c$, then
$b^2+c^2\ge(b+c)^2/2=a^2/2$. Consequently each squared deviation is at
most $8(U-B)/(9h_2)$, strictly below both squared distances to the
specified endpoints. Equivalently $G^2-6.85G$ and $7.82G-G^2$ are both
positive semidefinite.
