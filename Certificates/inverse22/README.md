# Thirty-five products suffice

The [33-product theorem](v33/README.md) applies after excluding 455. The proof below also covers 455 and uses a shorter check.

Assume the [four-family checkpoint](../continuation/README.md). Every possible global minimum has a labelling in which the same **35 inner products** determine its congruence class. The first one separates the reference by more than $.04055$. On the competing meshes, once the other nineteen points are fixed, the forces at the three missing points determine them with a uniform residual estimate.

Run both checks from the `Certificates` directory with the usual [runtime packages](../requirements.txt).

~~~bash
python3 -B inverse22/chart.py
python3 -B inverse22/check.py
~~~

The proof uses the earlier mesh classification and geometric bounds. It requires no further assumption on the designation of weak edges. It does not exclude any whole mesh or establish global minimality.

## Placement and matching

Use the [template labels](../continuation/switches.tsv) of the [37-product construction](../continuation/FORCES.md), namely $0000,0100,1100$ and the $(1,8)$ flip for the four competitors, and $0110$ for the reference. Measure $(8,15)$, then $(v,i)$ and $(v,j)$ in each of the following triples $(v,i,j)$, in order.

~~~text
(16,8,15)  (9,8,16)    (2,8,9)    (3,2,9)
(0,2,3)    (1,2,0)     (4,0,3)    (5,0,4)
(10,3,9)   (21,16,15)  (20,21,15) (14,20,15)
(13,20,14) (6,5,13)    (19,20,13) (18,21,19)
(11,10,18)
~~~

[The graph check](chart.py) verifies the permutations and all the oriented triangles on the competitors. The reference product $t_{8,15}$ is below $.29443$ and differs from $.334978$ by more than $.04055$, checked with the certified reference intervals. Every competitor has $t_{8,15}\ge .334978$ by [completion](../maps/GEOMETRY.md). Use one fixed labelling of the reference. In the remaining cases the [positive-determinant placement formula](../fourth/CHART.md#2-analytic-inverse) puts the nineteen measured vertices into a common frame. Reflect the whole tuple if necessary to match the verified orientation.

The omitted vertices $7,12,17$ are pairwise nonadjacent, with no common mesh neighbor in each pair. Consequently their three products are below $c=.115$ by the [marked pair theorem](../structure/README.md). The following positively oriented cycles consist solely of placed vertices.

| Omitted vertex | Boundary in cyclic order |
|---|---|
| 7 | $1,6,14,15,8,2$ |
| 12 | $4,11,19,13,5$ |
| 17 | $9,16,21,18,10$ |

Each boundary encloses the incident triangles of its vertex. The first one additionally encloses $(8,2,1)$ on every row except 455. This follows by the checked face incidences. Gluing the triangles gives a disk on the positive side of the directed boundary. Hence two completions of the same nineteen positions, even on different rows, place each omitted label in the same disk.

In the first completion, the corresponding point of the second completion belongs to a closed triangle of that disk. Its product with some triangle corner exceeds $.817$. Indeed, it is the direction of a convex combination of the corners whose norm exceeds $.817$ by the plane-height bound. Its products with the corners average to this norm with those weights. Products with the placed corners are below $.795$ by separation in the second completion. Thus the product of the two corresponding omitted points exceeds $.817$.

## A quantitative comparison

Here is the analytic assertion used after placement. Let $X,X'$ be two unit tuples with energies at most $U=185.28753615$ and off-diagonal products at most $.795$. Suppose they agree at nineteen labels, the remaining three have pairwise products at most $.115$ in each tuple, and each of these labels has product at least $.817$ with its counterpart. Put
$$
 f(t)=(2-2t)^{-1/2},\qquad
 G_i(X)=\sum_{j\ne i} f'(x_i\cdot x_j)(x_j-(x_i\cdot x_j)x_i).
$$
If $d=\max_i\|x_i-x_i'\|>0$, then at **every** label $i$ attaining this maximum,
$$
 (x_i-x_i')\cdot(G_i(X)-G_i(X')) > .18\,d^2.
$$
In particular there is at most one stationary completion. If one completion is stationary, the maximum displacement to a feasible trial completion is at most the maximum norm of its three missing-point forces divided by $.18$. Feasibility here includes both energy and product hypotheses. No existence of a stationary completion for arbitrary measurements is claimed.

To prove the assertion, fix such an $i$, denote the two positions by $x,x'$, and put
$$
 \delta=d/2,\quad q=\delta^2,\quad p=1-q,\quad
 \xi=(x-x')/d,\quad m=(x+x')/2.
$$
Then $0<q\le .0915<.092$, $\|\xi\|=1$, $m\perp\xi$, $\|m\|^2=p$. At the respective poles use tangent unit vectors
$$
 a=(\delta x-\xi)/\sqrt p,\qquad
 a'=(\delta x'+\xi)/\sqrt p.
$$
We lower-bound the force difference dotted with $\xi/d$. A label $y,y'$ with $t=x\cdot y$, $v=x'\cdot y'$ contributes
$$
 Q_y=\frac{(\xi\cdot y) f'(t)-(\xi\cdot y') f'(v)}{d}
       -\frac{t f'(t)+v f'(v)}2.
$$
For a fixed label $y=y'$ this becomes
$$
 Q_y=(\xi\cdot y)^2 f'[t,v]-\tfrac12(t f'(t)+v f'(v)),
$$
where $f'[t,v]$ is the divided difference of $f'$ with limiting value $f''(t)$.

For either remaining moving label, write $n=(y+y')/2$, $\eta=(y-y')/d$, $A_0=\xi\cdot n$, $B_0=m\cdot\eta$. Then $(t-v)/d=A_0+B_0$, $\|\eta\|\le1$ and the first term of $Q_y$ is
$$
 A_0(A_0+B_0) f'[t,v]+(\xi\cdot\eta)\frac{f'(t)+f'(v)}2 .
$$
Use $A_0(A_0+B_0)\ge -B_0^2/4\ge -1/4$ and $0<f'[t,v]\le3(2-2c)^{-5/2}$. The checker verifies $3(2-2c)^{-5/2}/4<.18$. Therefore
$$
 Q_y\ge-\tfrac12\big[(1+t)f'(t)+(1+v)f'(v)\big]-.18 .
$$

## Harmonic comparison

The rational [witness](bound.json) stores all entries in units of $10^{-11}$. It specifies $A>0$, $h_0,\ldots,h_{14}\ge0$, quadratics $C,G$ under the keys "near" and "far", and linear polynomials $w_{\ell k}$ in $q$, with coefficients in ascending order. The three angular orders are $k=0,1,2$. Set
$$
 H(t)=\sum_{\ell=0}^{14} h_\ell P_\ell(t),\quad
 L(t,u)=\sum_{\ell=1}^{14}\left[
 w_{\ell0}P_\ell(t)+2\sqrt{qp}\,w_{\ell1}P_\ell'(t)u
 +w_{\ell2}P_\ell''(t)(2u^2-1+t^2)\right].
$$
The $P_\ell$ are Legendre polynomials with $P_\ell(1)=1$. Omit zero weights. For the other slots $k\le\ell$, $h_\ell>0$. Write $\lambda_{\ell k}=w_{\ell k}$ except for $\lambda_{\ell1}=2\sqrt{qp}\,w_{\ell1}$ and define
$$
 D(q)=\sum_{\ell,k}\frac{(\ell+k)!}{(1+\mathbf1_{k>0})(\ell-k)!}
                 \frac{\lambda_{\ell k}^2}{2h_\ell}.
$$
The [exact checker](check.py) proves the following inequalities.

1. $H(t)\le A f(t)$ for $-1\le t\le .795$.
2. $210h_0-\tfrac{21}2\sum_{\ell>0}h_\ell-AU-D(q)+19C(q)+2G(q)>.18$ for $0\le q\le .092$.
3. For each fixed label, with $u=a\cdot y$, $u'=a'\cdot y$,
$$
 Q_y+\tfrac12[A f(t)+L(t,u)+A f(v)+L(v,u')]\ge C(q).
$$
4. For $-1\le t\le c$ and $u^2\le1-t^2$,
$$
 A f(t)+L(t,u)-(1+t)f'(t)-.18\ge G(q).
$$

For the twenty-one labels other than $i$, apply 1 to all their mutual products. The spherical harmonic addition formula in the frame with pole $x$ and first tangent vector $a$ gives, in each degree $\ell>0$, nonnegative squares of summed harmonic modes. The real modes of orders $0,1,2$ are exactly $P_\ell(t),P_\ell'(t)u,P_\ell''(t)(2u^2-1+t^2)$. Their squared sums have coefficients $h_\ell/(2n_{\ell k})$, with $n_{\ell k}=(\ell+k)!/[(1+\mathbf1_{k>0})(\ell-k)!]$. Completing these squares as in the [marked pair argument](../structure/README.md#separation-and-the-first-common-neighbor) yields
$$
 A E(X) \ge 210h_0-\tfrac{21}2\sum_{\ell>0} h_\ell-D(q)
 +\sum_{y\ne x}\big[A f(t)+L(t,a\cdot y)\big].
$$
The negative term removes the diagonal. Average with the primed inequality and use $E(X),E(X')\le U$. Adding the resulting nonpositive expression to $\sum Q_y$ gives a lower bound. Apply 3 to the nineteen fixed labels and 4 at both ends of each moving pair, with the moving-label estimate above. The result exceeds $.18$ by 2. This proves the claimed force inequality.

## Replaying the polynomial tests

For 1 use the chord variable $r$ with $t=1-r^2/2$ and check $A-rH(t)>0$ on $[.64,2]$. For 2 check the polynomial directly. Both use [rational Bernstein subdivision](../structure/separation/univariate.py).

For 3 write $r=\sqrt{2-2t}$, $s=\sqrt{2-2v}$, $R=(r+s)/2$, $z=(s-r)/(2\delta)$, $M=(t+v)/2$. The reverse triangle inequality gives $|z|\le1$. Then
$$
 \xi\cdot y=Rz,\quad M=m\cdot y,\quad
 \sqrt p\,u=\delta M-pRz,\quad \sqrt p\,u'=\delta M+pRz.
$$
In particular $S=p(1-R^2z^2)-M^2\ge0$. Use $r=R-\delta z$, $s=R+\delta z$ and
$$
 (rs)^3(\xi\cdot y)^2f'[t,v]=R(3R^2+\delta^2 z^2)z^2.
$$
Multiply the difference in 3 by $2p(rs)^3$. All powers of $z$ and $\delta$ are even, checked before halving exponents. Prove nonnegativity on the box for $(R,z^2,q)$ given by $[.64,2]\times[0,1]\times[0,.092]$ wherever $S\ge0$.

For 4 use $R=\sqrt{2-2t}$, $e=\sqrt{q/p}$, so $q=e^2/(1+e^2)$. Multiply by $R^3(1+e^2)^2$. Prove nonnegativity on $[1.33,2]\times[-1,1]\times[0,.32]$ for $(R,u,e)$ wherever $S=1-t^2-u^2\ge0$.

The two box tests form exact integer-scaled Bernstein coefficients with [the earlier transform](../structure/separation/kernel.py). Each tensor has its own positive scale. The test is rounded down to 30 bits and $S$ rounded up. On each box it suffices that the first tensor dominate a nonnegative multiple of the second coefficientwise. This implies the polynomial is nonnegative wherever $S\ge0$. A floating comparison proposes a multiplier only. The actual check uses integer cross products of absolute size at most $2^{60}$. Midpoint subdivision rounds outwards, with the lower tensor averaged down and the upper tensor averaged up. The two tests pass on 261 and 29 boxes respectively. The witness was obtained by optimizing the displayed bounds on finite samples with a second-order cone solver and then rounding and reducing the claimed margins. No grid or solver output establishes an inequality.
