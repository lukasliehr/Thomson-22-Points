# Thirty-three measurements on three meshes

The [two-cell version](../../sparse22/TWO.md#thirty-three-actual-contact-measurements) uses the force inequality proved here with a new placement order. All 33 measurements in that version are contacts, including on the reference.

**Theorem.** Assume the [four-family checkpoint](../../continuation/README.md) and the additional exclusion of 455. Each possible global minimizer has a labelling in which the same **33 pair products** determine its congruence class. The first product separates the reference from every competitor by more than $.04055$. The eighteen measured vertices determine the four missing ones by their forces, with a quantitative estimate below.

Run the check from the `Certificates` directory.

~~~bash
bash inverse22/v33/run.sh
~~~

It uses Python with [the project dependencies](../../requirements.txt), a C++20 compiler and assertions. The checker verifies the new deductions, taking the three-row reduction as an input. It does not exclude any of the three rows or show existence of a stationary completion for arbitrary measurements.

The [four-cell theorem](../../sparse22/README.md) gives a sharper interpretation after removing 262. In the [common labels](../../sparse22/labels.tsv), all **32 products after the first** are true contact products on every remaining competitor and on the reference. The first is a diagonal of the third cell. This uses the same placement sequence and the same force bound.

## 1. Matching the omitted points

Use the [template permutations](../../continuation/switches.tsv) $1100,0100,0000$ for rows 262, 264, 12279, respectively, and $0110$ for the reference. Measure the product at $(8,15)$, then the products at $(v,i)$ and $(v,j)$ in each of these triples $(v,i,j)$, in order.

~~~text
(7,15,8)    (16,8,15)   (9,8,16)    (2,8,9)
(3,2,9)     (0,2,3)     (4,0,3)     (5,0,4)
(10,3,9)    (12,5,4)    (13,5,12)   (6,5,13)
(19,13,12)  (20,13,19)  (21,16,15)  (18,21,19)
~~~

[The graph check](chart.py) verifies the permutations, the list of distinct pairs and all sixteen oriented faces on every competing mesh. The reference product $t_{8,15}$ is below $.29443$ and differs from $.334978$ by more than $.04055$, checked with the certified reference intervals. Use a single fixed reference labelling. Every competing product at $(8,15)$ is at least $.334978$ by [completion](../../maps/GEOMETRY.md).

On the competitors choose the global reflection giving positive determinants on the listed triples. Fix the two starting points using their product. At each subsequent step the two products with known parents determine the projection onto their span. The positive determinant uniquely chooses the perpendicular component, as in the [placement formula](../../fourth/CHART.md#2-analytic-inverse). Thus two tuples with the same measurements can be aligned to agree at eighteen vertices.

The four remaining vertices have the following positively oriented boundaries made of placed vertices. The contact column uses the [certified restrictions](../../continuation/restrictions.json) after applying the permutations.

| Vertex | Boundary in cyclic order | Four contacts | Further common edge |
|---|---|---|---|
| 1 | $0,5,6,7,8,2$ | $0,2,6,7$ | $8$ |
| 11 | $3,10,18,19,12,4$ | $4,10,12,18$ | $19$ |
| 14 | $6,13,20,15,7$ | $6,7,13,20$ | $15$ |
| 17 | $9,16,21,18,10$ | $9,10,16,18$ | $21$ |

Each boundary encloses the incident triangles of its vertex. The first also encloses $(0,5,6)$ except on 262. The second additionally encloses $(4,3,10)$ on 12279. These statements follow by gluing the checked oriented triangles along the stated interior edges. Each is a disk on the positive side of a simple cycle, so even across different meshes the two positions of a given omitted label are in the same disk.

The position in the second tuple belongs to some closed triangle of that disk in the first. It is the direction of a convex combination of the corners. The [triangle plane height](../../maps/GEOMETRY.md) exceeds $.817$, so the norm of the combination exceeds $.817$. This norm is the weighted mean of the products of the position with the corners. Every placed corner has product below $.795$ by separation in the second tuple. The two positions at the omitted label therefore have product greater than $.817$.

Among the six pairs of omitted labels all are nonedges. Only $(1,14)$ and $(11,17)$ can have a common mesh neighbor. For the other four, the [marked pair theorem](../../structure/README.md) gives product below $.115$. From any omitted label the eighteen fixed labels include at least twelve common nonedges, four designated contacts and one further common mesh edge. These are disjoint categories. The remaining fixed label may be treated without any further information.

## 2. Comparing two force sums

Write $X,X'$ for the aligned tuples, with energies at most $U=185.28753615$ and the product bounds above. For $f(t)=(2-2t)^{-1/2}$ put
$$
 G_i(X)=\sum_{j\ne i} f'(x_i\cdot x_j)(x_j-(x_i\cdot x_j)x_i).
$$
Suppose $d=\max_i\|x_i-x_i'\|>0$. At each label $i$ attaining this maximum, we will prove
$$
 (x_i-x_i')\cdot(G_i(X)-G_i(X'))>.02\,d^2.
$$
This contradicts stationarity of both tuples. If one tuple is stationary, the distance $d$ to a feasible trial is bounded by fifty times the largest norm of the four trial forces. The trial must satisfy the hypotheses used here, including the energy bound.

For the maximizing label put $x=x_i$, $x'=x_i'$, and
$$
 \delta=d/2,\quad q=\delta^2,\quad p=1-q,\quad
 m=(x+x')/2,\quad \xi=(x-x')/d .
$$
Then $q<.0915$, $m\perp\xi$, $\|m\|^2=p$ and $\|\xi\|=1$. At the respective poles use tangent unit vectors
$$
 a=(\delta x-\xi)/\sqrt p,\qquad
 a'=(\delta x'+\xi)/\sqrt p.
$$
For any other label write $y,y'$ for its positions, $t=x\cdot y$, $v=x'\cdot y'$, $u=a\cdot y$ and $u'=a'\cdot y'$. Its contribution to the force difference dotted with $\xi/d$ is
$$
 Q_y=\frac{(\xi\cdot y) f'(t)-(\xi\cdot y') f'(v)}{d}
       -\frac{t f'(t)+v f'(v)}2 .
$$
The goal is $\sum Q_y>.02$.

## 3. Two harmonic comparisons

Use the [first witness](low.json) on $0\le q\le .04$ and the [second](high.json) on $.04\le q\le .0915$. Both tests cover equality at $.04$. Every stored integer denotes a multiple of $10^{-12}$. The fields give $A>0$, the nonnegative coefficients $h_0,\ldots,h_{14}$, six quadratics $C_0,\ldots,C_5$ and linear polynomials $w_{\ell k}$ in $q$, all in ascending order. The three angular orders are $k=0,1,2$ and $\ell$ starts at one for the weights. With $P_\ell$ the Legendre polynomials normalized by $P_\ell(1)=1$, put
$$
 H(t)=\sum_{\ell=0}^{14}h_\ell P_\ell(t),\qquad
 L_k(t)=\sum_{\ell=1}^{14}w_{\ell k}(q)P_\ell^{(k)}(t),
$$
$$
 L(t,u)=L_0(t)+2\sqrt{qp}\,L_1(t)u+L_2(t)(2u^2-1+t^2).
$$
Ignore zero weights. For the remaining slots $k\le\ell$ and $h_\ell>0$. Write $\lambda_{\ell k}=w_{\ell k}$ except for $\lambda_{\ell1}=2\sqrt{qp}\,w_{\ell1}$ and define
$$
 n_{\ell k}=\frac{(\ell+k)!}{(1+\mathbf1_{k>0})(\ell-k)!},\qquad
 B(q)=210h_0-\tfrac{21}2\sum_{\ell>0}h_\ell-AU
 -\sum_{\ell,k}\frac{n_{\ell k}\lambda_{\ell k}^2}{2h_\ell}.
$$

The checks establish $H(t)\le A f(t)$ on $[-1,.795]$ and $B(q)+\sum_j N_j C_j(q)>.02$. The multiplicities $N_j$ are the respective columns below. The remaining tests prove for each required label in class $j$
$$
 Q_y+\tfrac12\big(A f(t)+L(t,u)+A f(v)+L(v,u')\big)\ \ge\ C_j(q).
 \tag{1}
$$

| $j$ | Type | Both products in | First witness | Second witness |
|---|---|---|---:|---:|
| 0 | Fixed nonedge | $[-1,.475]$ | 0 | 12 |
| 1 | Fixed contact | $[.475,.795]$ | 0 | 4 |
| 2 | Further fixed edge | $[.334978,.795]$ | 0 | 1 |
| 3 | Other fixed | $[-1,.795]$ | 18 | 1 |
| 4 | Moving | $[-1,.115]$ | 2 | 2 |
| 5 | Moving | $[-1,.475]$ | 1 | 1 |

To see why these tests suffice, apply the minorant to the 210 interactions among the twenty-one labels other than $i$. In each positive degree the spherical harmonic addition formula in the frame with pole $x$ and first tangent vector $a$ gives nonnegative squares of summed harmonic modes. The real modes of orders $0,1,2$ used here are $P_\ell(t),P_\ell'(t)u,P_\ell''(t)(2u^2-1+t^2)$. Their squared sums have coefficients $h_\ell/(2n_{\ell k})$. Completing the squares with the stated weights and removing the diagonal gives
$$
 0\ge A(E(X)-U)\ge B(q)+\sum_{y\ne x}\big(A f(t)+L(t,u)\big).
$$
Average with the primed inequality. Adding the resulting right hand side to $\sum Q_y$ gives a lower bound. By (1) this is at least $B(q)+\sum N_j C_j(q)>.02$, as required.

## 4. Fixed labels and the polynomial tests

For $y=y'$ the expression for $Q_y$ reduces to
$$
 Q_y=(\xi\cdot y)^2 f'[t,v]-\tfrac12(t f'(t)+v f'(v)),
$$
where $f'[t,v]$ is the divided difference of $f'$ with limiting value $f''(t)$. Use chords $r=\sqrt{2-2t}$, $s=\sqrt{2-2v}$, $R=(r+s)/2$, $z=(s-r)/(2\delta)$ and $M=(t+v)/2$. The reverse triangle inequality gives $|z|\le1$. Then
$$
 \xi\cdot y=Rz,\quad M=m\cdot y,\quad
 \sqrt p\,u=\delta M-pRz,\quad
 \sqrt p\,u'=\delta M+pRz.
$$
Consequently $p(1-R^2z^2)-M^2\ge0$. If $r,s\in[l,h]$, then $(R-l)^2-qz^2$ and $(h-R)^2-qz^2$ are also nonnegative.

[The polynomial checker](fixed.py) multiplies the difference in (1) by $2p(rs)^3$ and substitutes $r=R-\delta z$, $s=R+\delta z$. It uses
$$
 (rs)^3(\xi\cdot y)^2 f'[t,v]=R(3R^2+\delta^2 z^2)z^2 .
$$
All powers of $z$ and $\delta$ are even, checked before halving exponents. The test in $(R,z^2,q)$ covers $[l,h]\times[0,1]$ times the required $q$ interval, with the three constraints just given. For the second witness it extends the upper endpoint to $.09181$. The univariate tests use the same band for the budget and $A-rH(1-r^2/2)>0$ on $[.64,2]$ for the minorant.

The [basis conversion](../check.py) forms exact integer-scaled Bernstein coefficients with the [earlier transform](../../structure/separation/kernel.py). Each tensor has its own positive scale. The test is rounded down to 30 bits and each constraint rounded up. On a box it suffices that the test dominate a nonnegative multiple of one constraint coefficientwise. A floating comparison proposes a multiplier. Integer cross products with absolute size at most $2^{60}$ decide acceptance. Midpoint subdivision rounds outwards, with lower coefficients averaged down and upper coefficients averaged up.

## 5. The other three displacements

For a moving label set
$$
 n=(y+y')/2,\quad \eta=(y-y')/d,\quad
 X_0=\xi\cdot n,\quad Y=\xi\cdot\eta,\quad
 D=(t-v)/d,\quad M=(t+v)/2.
$$
Here $\gamma=\|\eta\|^2\le1$, $\|n\|^2=1-q\gamma$, $n\perp\eta$, $D=X_0+m\cdot\eta$, and $m\cdot n=M-qY$. Use the additional coordinates
$$
 Z=X_0-D/2,\qquad V=Y-M,\qquad J=Z+(\tfrac12-q)D .
$$
Exchange the two tuples if necessary for this one label to take $D\ge0$, since (1) is symmetric. We have $0\le D\le2$, $|Z|\le1$, $|V|\le2$, $|Y|\le1$, $t=M+\delta D$, $v=M-\delta D$ and
$$
 \sqrt p\,u=-\delta V-J,\qquad \sqrt p\,u'=-\delta V+J .
$$
With $r,s$ the respective chords, direct substitution yields
$$
 Q_y=b D J+k V,\quad
 b=\frac{2(r^2+rs+s^2)}{(r+s)(rs)^3},\quad
 k=\frac{(r+s)(r^2-rs+s^2)}{2(rs)^3}.
$$
Indeed $b=f'[t,v]$, $k=(f'(t)+f'(v))/2$, the first term of $Q_y$ is $b D X_0+kY$ and the subtracted average is $Mk+qbD^2$.

The [interval test](moves.cpp) enforces the product caps, $u^2\le1-t^2$, $(u')^2\le1-v^2$ and the following projections of $n,\eta$ onto the perpendicular pair $m,\xi$.
$$
 p X_0^2+(M-qY)^2\le p,\qquad
 (D/2-Z)^2+pY^2\le p.
$$
To keep both projections consistent, put $N=M-qY$, $T=D/2-Z$, $E=T^2+pY^2$. The squared length of the projection of $\eta$ is $E/p\le\gamma$. For the residual vectors after projection, $p$ times their respective squared lengths are bounded above by
$$
 R_n=p-pX_0^2-N^2-qE,\qquad R_\eta=p-E.
$$
Here the first bound uses $\|n\|^2=1-q\gamma$. Their residual inner product times $p$ is $-pX_0Y-NT$ since $n\perp\eta$. The test requires $R_n,R_\eta\ge0$ and $(pX_0Y+NT)^2\le R_nR_\eta$.

When $M>-.8$ the following two bounds also apply.
$$
 Z^2\le p(1-M^2-(M+1)V),\qquad
 Z^2\le p(1-M^2-(M-1)V).
$$
To prove them, apply Cauchy–Schwarz to $(\xi+\eta)\cdot(m-n)=-2Z$ and $(\xi-\eta)\cdot(m+n)=2Z$. The upper bounds for $4Z^2$ are
$$
 (1+\gamma\pm2Y)\big(2-q(1+\gamma)\mp2(M-qY)\big).
$$
The derivatives in $\gamma$ are $2\mp2M-2q(1+\gamma)>0$ on this range. At $\gamma=1$ the two bounds for $Z^2$ become $(1\pm Y)(1\mp M)-q(1-Y^2)$. When $Y\le M$ use the upper signs and $1-Y\ge1-M$ to get $p(1+Y)(1-M)$. When $Y\ge M$ use the lower signs and $1+Y\ge1+M$ to get $p(1-Y)(1+M)$. In each case the result is the smaller of the two claimed bounds.

## 6. Interval arithmetic

The final boxes use $(M,D,\delta,Z,V)$ in $[-1,c]\times[0,2]\times I\times[-1,1]\times[-2,2]$, with $c=.115$ or $.475$ and $I=[0,.2]$ or $[.2,.303]$. At a node discard an impossible box by the inequalities above, or prove (1) by a nonnegative lower endpoint. Otherwise bisect a coordinate, using overlapping closed children. No box is accepted by reaching a depth limit.

[The table builder](tables.py) encloses the radial polynomials on $2^{14}$ chord subintervals of $[1,2]$. It combines $L_0+(t^2-1)L_2$ with the constant and linear terms of $-C_4(q)$ and $A/r$, multiplying this entire expression by $r$. Together with $L_1,L_2$ this gives three polynomials linear in $q$. Store their values at $q=.02$ or $.065$ according to the band and their three slopes. Subtract the remaining quadratic term separately and add $C_4-C_5$ in class 5. Thus the same table works for both caps. Each initial univariate Bernstein vector is floored at scale $2^{41}$. The midpoint steps average down, so a correction of $1+14n$ in these units more than covers all rounding errors for a vector of length $n$. The code checks the initial size before signed 64-bit averaging. Ranges round out to scale $2^{23}$.

The C++ checker uses this last scale throughout. Signed products are formed after checking the absolute operands are below $2^{31}$. Every constructed interval has endpoint magnitudes below $2^{34}$. Square roots proposed in floating point are checked by integer squaring. Range lookups cover all intersected chord subintervals.

Three algebraic changes reduce the number of interval subdivisions. The identity
$$
b=\int_0^1 f''((1-z)t+zv)\,dz
$$
and $f'''>0$ show that $b$ decreases in each chord. Evaluate its extrema at the two ordered corners. Use $k=(r^{-3}+s^{-3})/2$. For the radial part, recenter $g_0+(q-q_c)g_1+q^2g_2$ about the current interval midpoint $Q$ as
$$
g_0+(Q-q_c)g_1+Q^2g_2+(q-Q)(g_1+2Qg_2)+(q-Q)^2g_2.
$$
Finally combine the two angular contributions with the force terms before enclosing them. The remaining expression is
$$
\begin{aligned}
 &[k-q(L_1(t)+L_1(v))]V+[bD+\delta(L_1(v)-L_1(t))]J\\
 &+\frac{(L_2(t)+L_2(v))(J^2+qV^2)+2\delta (L_2(t)-L_2(v))JV}{p}.
\end{aligned}
$$
All three equalities hold pointwise. The common subexpressions avoid paying twice for the same interval width. Split the coordinate of largest integer-weighted width. The four moving-label checks now visit $316785+150219+1451447+434671=2353122$ boxes in total, including internal nodes.

The weights were proposed by fitting the two harmonic comparisons on sampled points with a second-order cone solver, adding constraints at low residuals, rounding the coefficients and reducing the claimed margins. Only the subsequent inequalities on the full domains enter the proof.
