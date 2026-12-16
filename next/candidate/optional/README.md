# Smaller certificate for case 2

The main case-2 replay is entirely rational. The optional command
`python3 -B next/candidate/optional/replay.py` proves that same case with
a smaller, degree-eight witness and an additional angle argument. It uses
NumPy, gmpy2 and python-flint. It gives $E\ge185.2881143625773329$.

## Exact angle charge

Assign a fixed rational price $c_i$ to each vertex, constant on each of
the three orbits. For a face $F$ let $\Theta_F=\sum_{i\in F}c_i\theta_{F,i}$
be the sum of its spherical angles with these weights. The embedded
triangulation covers the sphere exactly once and its small triangular
faces are nondegenerate. Hence

$$\sum_F\Theta_F=2\pi\sum_i c_i.$$

For each of three face representatives $T$, the file gives a polynomial
$P_T$ in normalized product Chebyshev coordinates. All coefficients and
prices use units $2^{-42}$. The checker proves $P_T-\Theta_T\ge-\epsilon_T$
for the constants in `budget` of [angbound.py](angbound.py). As in the
[ordinary comparison](../README.md), take the uniform average under graph
automorphisms. If $n_T$ is the number of images of $T$, this makes

$$\sum_T n_T(\langle P_T\rangle+\epsilon_T)-2\pi\sum_i c_i\ge0.$$

The checker subtracts this extra nonnegative affine expression in the
moments. It uses Arb to justify a rational lower bound on $2\pi\sum_i c_i$.
It also groups residual coefficients of moments exchanged by the
stabilizer of a triple. Those moments agree by uniform averaging.

## Proving a polynomial comparison

Use $u,v,w$ for the three inner products, $u=m+r x$, and write
$d=\sqrt{\Delta}$, $\Delta=1+2uvw-u^2-v^2-w^2$. The angle opposite $u$
is $\arccos((u-vw)/\sqrt{(1-v^2)(1-w^2)})$.
Differentiate this and its cyclic variants. If $c_u,c_v,c_w$ denote
the prices of the vertices opposite these products, then for
$F=P_T-\Theta_T$,

$$
 \partial_x F = \frac{A d-B}{(1-u^2)d},\qquad
 A=(1-u^2)\partial_x P_T,\qquad
 B=r\left(c_v(w-uv)+c_w(v-uw)-c_u(1-u^2)\right).
$$

There are analogous formulas on the other axes. In each rectangular box
enclose $d$ between $L$ and $H$ using the Bernstein range of $\Delta$.
If $L=0$, subdivide further. Otherwise $s=L+H$ gives

$$
 s(A d-B)=A\Delta+A s^2/4-Bs-A(d-s/2)^2.
$$

The first three terms are combined coefficient by coefficient in the same
tensor Bernstein basis, and the last has magnitude at most
$\max |A|(H-L)^2/4$. Dividing by $sL(1-\max u^2)$ gives a bound for the
absolute derivative. The mean-value inequality on the full box bounds
the difference of $F$ from its center by the sum of the three derivative
bounds times the respective halfwidths. The center polynomial is evaluated
by its Bernstein weights and the center angles by Arb. An inconclusive
test forces subdivision or failure. A cell can also be dropped if the
upper bound on the shifted face determinant is negative or if the edge
intervals force a weak edge with a rim below $.515$.

## Arithmetic

The checker converts the three polynomials $A,A\Delta,B$ on each axis,
$\Delta$ and one quarter the shifted determinant to tensor Bernstein degree
11, and $P_T$ to tensor degree 8. Conversion uses rational arithmetic,
followed by flooring at scale $S=2^{29}$. Each midpoint substitution
again floors the result. A coefficient at depth $j$ is between its stored
integer and that integer plus $1+j$, in units $1/S$. The enclosure for
$d$ uses integer square roots and scale $M=2^{13}$.

The arrays of signed 64-bit integers start with absolute coefficients below
$2S$ and retain that bound under rounded averaging. Each subdivision
matrix has nonnegative entries with column sums at most $2^{11}$.
The center evaluation multiplies the scale by $2^{24}$. In the derivative
bound write $Z=M(L+H)<4M$. The most demanding integer array operation
forms $A Z^2+4 M^2(A\Delta)-4 Z M B$ on stored coefficients.
Its terms have combined absolute value below $2^{62}$. The correction for
rounding and the final rational divisions use unbounded integers.
