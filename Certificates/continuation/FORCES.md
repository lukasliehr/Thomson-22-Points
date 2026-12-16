# Recovering the last two points from equilibrium

**Theorem.** For every possible global minimum there is a labelling in which the same 37 pair products determine all 22 points up to an orthogonal transformation. The first product separates the reference from every remaining competitor by more than $.04055$. The reconstruction uses a uniform contraction, so it also gives residual tests on a proposed configuration.

Use the [mesh and contact deductions](README.md) with $a=.475$, $b=.795$, $l=.334978$ and $c=.115$. Labels in this proof are the **template** indices, before applying the permutation in [switches.tsv](switches.tsv). The four competitors use, respectively,

| Original row | Template choice |
|---:|:---:|
| 262 | 1100 |
| 264 | 0100 |
| 455 | replacement of $(1,8)$ |
| 12279 | 0000 |
| 10157, the reference | 0110 |

The four competing triangulations share 57 edges and 34 faces. For all five possibilities the [finite check](force_inverse.py) establishes the following facts.

* $x_9\cdot x_2$, $x_{18}\cdot x_{19}$ and $x_{20}\cdot x_{19}$ are at least $a$. The checked exclusions of weak positions matter here. Membership in the triangulation alone would only give $l$.
* The pairs $(9,19),(18,2),(20,2)$ are nonedges without even a common **mesh** neighbor. Their products are below $c$ by the [marked pair theorem](../structure/README.md).
* All competing meshes contain $(8,15)$. In the reference labelling its product is below $.29443$ by the [reference check](../local/LOCAL.md), while a competing minimum has product at least $.334978$. Thus the difference is greater than $.04055$.

## Placing twenty points

Measure $(8,15)$, then $(v,i)$ and $(v,j)$ in each of the following triples $(v,i,j)$, in row order.

```text
(7,15,8)    (14,15,7)   (6,14,7)
(1,6,7)     (13,14,6)   (5,13,6)
(12,13,5)   (4,12,5)    (0,4,5)
(3,4,0)     (11,12,4)   (16,8,15)
(9,8,16)    (10,3,9)    (17,10,9)
(18,11,10)  (20,14,13)  (21,16,15)
```

All 18 triangles are common oriented faces of the competing meshes. Choose one global reflection to make their determinants positive. The interval evaluation verifies these same signs on the reference separately, since two of the triangles use its other diagonal. Apply the [analytic placement formula](../fourth/CHART.md#2-analytic-inverse) successively, starting with $x_8=(1,0,0)$ and $x_{15}=(t,\sqrt{1-t^2},0)$. Every required parent product is known when used. For the competing meshes the squared volume exceeds $.047$ on every step. This recovers all but $x=x_2$ and $y=x_{19}$ using $1+2\cdot18=37$ measurements.

## Undoing a single force

For a known point $w$ put $P_w=I-ww^T$ and
$$
 F_w(z)=\frac{P_w z}{(2-2 w\cdot z)^{3/2}}.
$$
This is the contribution of a unit point $z$ to the tangential gradient at $w$. For $t=w\cdot z$, its squared norm is
$$
 h(t)=\frac{1+t}{8(1-t)^2}.
$$
The function is strictly increasing on $[-1,1)$. For a tangent input $v$ with $\|v\|^2\ge h(a)$ the near inverse is
$$
 t=1-\frac4{1+\sqrt{1+64\|v\|^2}},\qquad
 J_w(v)=tw+(2-2t)^{3/2}v.
$$
For smaller inputs put $t=a$ in the expression for $J_w$. This extension maps into the closed **unit ball** and agrees continuously at the boundary. The inner disk maps to a plane disk and the exterior maps to the sphere.

The Lipschitz constant is at most $K=(2-2a)^{3/2}$. Indeed the azimuthal stretch of the exterior map is $(2-2t)^{3/2}$. Writing $t=\cos\theta$, the absolute derivative of $\sqrt{h(\cos\theta)}$ with respect to $\theta$ is $(3+t)/(2(2-2t)^{3/2})$. Its reciprocal is the radial stretch of the inverse, also at most $K$. These two output directions are perpendicular. The derivative on the inner disk has norm $K$. Splitting a straight segment at the circle proves the global Lipschitz estimate.

## Controlling the other force

For any point $z$ in the closed ball first project it onto the halfspace $w\cdot z\le c$, replacing it by $z-(w\cdot z-c)_+ w$. The projection does not increase distance, preserves the ball and leaves every feasible far point unchanged. Evaluate $F_w$ on this clipped input and call the result $D_w(z)$.

On the convex clipped ball let $t=w\cdot z$. The differential of $F_w$ applied to $u$ is
$$
 (2-2t)^{-3/2}\left(P_w u + \frac{3(w\cdot u)}{2(1-t)}P_w z\right).
$$
By orthogonality of the input decomposition, Cauchy–Schwarz and $\|P_w z\|^2\le1-t^2$, its squared operator norm is at most
$$
 L^2=\frac{1+9(1+c)/(4(1-c))}{(2-2c)^3}.
$$
The same upper bound holds for the squared Lipschitz constant of $D_w$.

## A computable fixed point

Let $u=x_9$, $v=x_{18}$. At each of these two points form $R_w$ as the negative sum of forces from the other 19 already placed points. The known positions now define a self-map of the product of two closed unit balls,
$$
 \Phi(x,y)=\left(J_u(R_u-D_u(y)),\ J_v(R_v-D_v(x))\right).
$$
In the maximum of the two Euclidean norms it has Lipschitz constant at most $KL<.895$, checked by rational arithmetic. The contraction mapping theorem gives a unique fixed point. At any actual minimizing configuration both force equations hold, both far projections leave their arguments unchanged, and both near inverses return the true positions. Thus the fixed point must be the omitted pair. This works even if a product lies exactly on a contact threshold.

For an arbitrary trial pair $z$ in the two balls the fixed point is within $\|\Phi(z)-z\|_\infty/(1-.895)$. A fixed point off the unit sphere, a failed product bound or a nonvanishing unused force equation can rule out a measurement vector. In particular point 20 supplies a third force relation. The contraction by itself does not prove that the resulting tuple is feasible or minimal. There is also no claim that the 37 input intervals can be varied independently.

The [reconstruction test](force_inverse.py) uses the certified parameter enclosure, runs 120 iterations from the two known points and checks the final residual with Arb. It recovers all 231 unordered reference products within $10^{-50}$. The comparison for every competitor uses the graph, sign and Lipschitz arguments above. The $17$ and $.00122$ constants for the older list of 41 measurements are not used here.
