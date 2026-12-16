# The exact candidate and its certified basin

Use [prove.py](prove.py) with Python and python-flint. The [compact comparison](local.py) needs no tensor data. The optional switch `--wide` uses [43,719 additional bytes](tensor.txt) to enlarge the certified Gram radius from $0.0749$ to $0.365$. The full-graph comparison needs only the smaller radius. Both pass in the [replay](local.log). All norms of lists of off-diagonal products count **unordered** pairs once.

## A single scalar parameter

Take the six signed coordinate vectors, the four vectors $(\pm1,\pm1,\pm1)/\sqrt3$ with positive sign product and the twelve distinct signed permutations of $(1,1,s)/\sqrt{2+s^2}$ with negative sign product. Call their matrix of rows $P(s)$, ordered as in [model.py](model.py). Let $F(s)=E(P(s))$. Define $s_*$ as the unique root of $F'$ on $[.1996,.1998]$.

The interval computation checks $F''>0$ on this entire interval and opposite signs of $F'$ at the ends of the interval of width $10^{-104}$ printed in the log. It uses normalized linear rows $v_i(s)$, $g_i=(v_i\cdot v_i')/\|v_i\|^2$ and $g_i'=\|v_i'\|^2/\|v_i\|^2-2g_i^2$. For the normalized product $t$, differentiate $v_i\cdot v_j=t\|v_i\|\|v_j\|$ twice. This gives
$$
 F'=\sum f^3 t',\qquad F''=\sum (3 f^5(t')^2+f^3t''),\quad f=(2-2t)^{-1/2}.
$$
The scalar root starts at $0.199701665176688896565839616761$ and its energy starts at $185.287536149307582043997206980445$. The log gives a rigorous width $10^{-100}$ energy enclosure.

Write $P=P(s_*)$. It is stationary in the **unrestricted** problem. The signed permutation group with positive sign product acts transitively on each of the three sets. At a coordinate vector a half-turn fixes no nonzero tangent vector, and at a tetrahedron vertex the same holds for a threefold rotation. At a point in the remaining orbit the stabilizing reflection leaves just the tangent line of the parametrized curve. Thus the spherical gradient on this orbit is one common scalar times its nonzero parameter velocity, by equivariance. The vanishing derivative forces that scalar to be zero. Also $P^TP=\rho I$, $\rho=22/3$, by the sign changes, coordinate permutations and trace.

The checker verifies the graph, its 24 automorphisms, and the difference below $10^{-100}$ in each product from the separately normalized integer rows. At the root all 60 edge products exceed $.57735$, every product between distinct points is below $.72775$, and all nonedges have product below $.29443$. Each edge $ij$ is exposed in the convex hull by $p_i+p_j$, since $1+.57735>2(.72775)$. The hull is full dimensional and already has the maximum number of edges. Hence all 40 faces are triangles. Every orthogonal symmetry permutes the graph and the 24 explicit signed permutations exhaust its automorphisms.

## Alignment and the pair comparison

For another unit tuple $Y$, choose its simultaneous orthogonal transformation maximizing $\operatorname{tr}(P^TY)$. A singular value decomposition gives $P^TY\succeq0$. Put $d=Y-P$, $s_i=\|d_i\|^2$, $D=\sum s_i$, $M=d^Td$, $A=P^Td$, and $\delta=\|(y_i\cdot y_j-p_i\cdot p_j)_{i<j}\|$. Then $A$ is symmetric and $\sum_i p_i\times d_i=0$. Expanding the Gram difference gives
$$
\begin{aligned}
\delta^2&=\rho D+\|A+M\|_F^2-\|M\|_F^2/2\\
&=\tfrac12\|M+\sqrt2 A\|_F^2+
\operatorname{tr} M(\rho I+(2-\sqrt2)A).
\end{aligned}
$$
In the last term the trace is of the matrix product. As $A\succeq-\rho I$, the second identity yields $D\le3\delta^2/\rho$. The first then yields $\delta^2\ge\rho D-D^2/2$ on the increasing part of this quadratic. The tested radii give $D<r^2$.

For a pair write $a=p_i\cdot p_j$, $b=(2-2a)^{-1/2}$, $q=d_i\cdot d_j$, $L=p_i\cdot d_j+p_j\cdot d_i$, $z=b^2L$, $w=b^2q$. For $v=\|y_i-y_j\|$, $b^2v^2=1-2(z+w)$. The checks give $|z|<1/2$ by $|L|\le\sqrt{2D}$. Use
$$
 1/v\ge(3H-v^2 H^3)/2,\qquad H=b(1+z)
$$
by factoring $(vH-1)^2(vH+2)$. The expansion divided by $b$ is
$$
 1+z+w+\tfrac32 z^2+3zw+\tfrac52 z^3+z^4+(3+z)z^2w.
$$
The last two terms are at least $-49w^2/16$ by completing a square. Collisions are harmless by infinite energy.

## The quadratic and cubic forms

Flatten $d$ as a 66-vector. Let $(Ud)_i=p_i\cdot d_i=-s_i/2$, $J=I-U^TU$ and $Wd=\sum_i p_i\times d_i=0$. Define
$$
 d^TQd=\sum_{i<j}\left[b^3\big(q-a(s_i+s_j)/2\big)+\tfrac32 b^5 L^2\right].
$$
Stationarity converts $\sum b^3 L$ exactly into $-\sum b^3 a(s_i+s_j)/2$. Splitting $d=Jd-U^Ts/2$ gives the cubic
$$
 C(d)=\sum_{i<j}(3b^5 Lq+\tfrac52 b^7 L^3)-s^TUQJd.
$$
Its symmetric tensor has slices $C_i$, with $i$ now a scalar coordinate. For any positive definite $B$ and slices $F_i$ representing the same cubic, define
$$
 R_{ij}=\operatorname{tr}(B^{-1}F_i B^{-1}F_j).
$$
For symmetric slices, $d^TRd$ is the squared Frobenius norm of $B^{-1/2}(\sum d_i F_i)B^{-1/2}$. The operator norm is at most that norm, so $|C(d)|\le\sqrt{d^TRd}\,d^TBd$. All matrix positivity tests use interval elimination with positive pivots.

### Compact comparison

Use $r=.029$, $k=32$, $\mu=.015$. The checker proves $UQU^T\succ0$ and $B=JQJ+kU^TU+10W^TW-\mu I\succ0$. With $F_i=C_i$ it checks $R\prec34^2 I$. From $\sum q^2\le D^2/2$,
$$
 E(Y)-E(P)\ge (1-34r)d^TBd+
 [\mu-(k/4+(49/32)\max b^5)r^2]D \ge 10^{-6}D.
$$
This holds throughout $\delta\le.0749$.

### Wider comparison

Use $r=.135$, $k=20$, and $K=(kI-UQU^T)/4+K_0$, where $K_0$ has zero diagonal and entries $49b^5/32$ off the diagonal. The cost of the quartic terms is at most $s^TKs$ by $q^2\le s_i s_j$. The supplied $T\succ0$ dominates each diagonal matrix obtained by repeating each entry of a row of $K$ three times. Multiplying by $s_i$ and summing gives $s^TKs\le Dd^TTd$. The checker proves $B=JQJ+kU^TU+10W^TW-r^2 T\succ.05I$.

The compressed entries of $T$ and the 66 slices $F_i^0$ are in units of $10^{-6}$. The orbit expansion only proposes matrices. They are checked in full after correcting the slices by $F=F^0+\operatorname{Sym}(C-F^0)$, where the average over three cyclic permutations suffices by last-slot symmetry. This preserves the cubic exactly. The interval check gives
$$
 R\prec.99^2\frac{I/r^2+15 U^TU/r^2+100W^TW}{1+15r^2/4}.
$$
The quotient has quadratic value at most one since $\|Ud\|^2\le D^2/4$ and $Wd=0$. Thus $E(Y)-E(P)\ge .01d^TBd\ge.0005D$ throughout $\delta\le.365$.

The cubic comparison uses the alignment method of the 15-point proof, the local Worldstream study and the slice redistribution from its 18-point box calculation. [fit.py](fit.py) is an optional proposal program. The proof makes no assumption about convergence of its optimization.
