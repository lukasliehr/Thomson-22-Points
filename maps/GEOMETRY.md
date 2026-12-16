# Completing the graph while keeping metric information

The inputs are the [separation and planarity proof](../structure/README.md), the [degree and face bounds](../degrees/README.md) and the [covering proof](../hole/README.md). Their common hypotheses hold at an arbitrary global minimizer. All decimals below are rationals. [geometry.py](geometry.py) checks the scalar inequalities.

Put
$$
a=.475,\qquad b=.795,\qquad h=.817,\qquad l=2h^2-1=.334978,\qquad p=(1+a)/2.
$$
Write $G$ for the contact graph at $a$, drawn by shorter arcs. A **strong** edge means an edge in $G$. A **weak** edge will be an inserted diagonal. We will use the completed triangulation $T$ directly, so one inequality on $T$ can cover many possible choices of which edges are weak.

## 1. Each face is a convex disk

All contacts are crossing-free. All contact triangles have empty short side since every positive convex combination of their vertices has norm at least $\sqrt{(1+2a)/3}>b$. Indeed, a particle in its direction would have a weighted average product with the corners equal to that norm. The established count $H\le0$ then implies connectivity and that every face is a triangle or quadrilateral. More explicitly, on the separate sphere of each component Euler gives $H=8(c-1)+\sum_{|F|\ge4}(|F|-4)$ for $c$ components, using the degree lower bound to exclude immediate reversals. A boundary walk of length three or four cannot repeat a vertex without a loop or immediate reversal.

Take a four-cycle $ABCD$ bounding a face. Its vertices lie in the open hemisphere centered in the direction $A+C$, since $B,D$ have positive products with both. Project centrally to the tangent plane of this hemisphere. The face is on the bounded side. Otherwise all particles would lie in this hemisphere, contradicting the covering inequality at its opposite pole. If a corner lies inside or on the triangle of the other three, the segment to the opposite corner passes through the face interior. It would be a contact, since the inner corner is the normalization of a convex combination and the opposite corner has product at least $a$ with all three vertices of that triangle. This is impossible. The collinear boundary case follows by the same reasoning, with overlapping arcs already excluded. Thus the quadrilateral is strictly convex, and both diagonals are noncontacts. This argument needs no prior assumption of three-connectivity.

## 2. Transfer covering to the corners of a single face

Every direction in a closed face has product greater than $h$ with a corner of that face. To see this suppose $y$ has products at most $h$ with all corners. A particle $z$ with $y\cdot z>h$ would lie outside the face. The shorter arc from $y$ to $z$ meets a boundary side. For a side of length at most $\arccos a$ and a point whose products with both endpoints are at most $q$, its distance to the side is at least
$$
\alpha_q=\arccos(q/\sqrt p),\qquad q=h\ \text{or}\ b.
$$
This holds at an endpoint. At an interior closest foot with distance less than $\pi/2$, the product with the nearer endpoint is at least the cosine of that distance times $\sqrt p$, by the right triangle formula. Distances at least $\pi/2$ are harmless.

Apply this to $y$ and $z$ on the same side segment. The arc length is at least $\alpha_h+\alpha_b>\arccos h$, a contradiction. The last inequality follows by squaring $\sqrt{(p-h^2)(p-b^2)}>h(b-p)$. This step is what permits a **constrained** triangulation even if some contacts are not edges of the convex hull.

## 3. A facewise Delaunay choice

Triangulate each quadrilateral using the two outer facets of the hull of its four points, viewed radially from the origin. More precisely, on each ray through the projected quadrilateral take the point of the four-point convex hull farthest along the ray. Central projection and convexity give two triangles with a common diagonal, or a single planar quadrilateral where either diagonal works. For each of these triangles the unit plane normal $n$ chosen with positive plane height $d$ satisfies $n\cdot z\le d$ at the fourth vertex. Original triangular faces are kept.

We claim every resulting face has $d>h$. The point $dn$ is the Euclidean circumcenter in the triangle plane. If it lies in the closed triangle, $n$ is in the original face and the preceding covering statement gives the result. Otherwise the circumcenter is across the side opposite the unique obtuse angle of the Euclidean triangle. Use the same argument below for either kind of triangle.

For a side $AB$ let $t=A\cdot B$, $m=(A+B)/\|A+B\|$, $q=\sqrt{(1+t)/2}$ and let $e$ be the normal of $\operatorname{span}(A,B)$ pointing toward the third point $C$. Set $s=m\cdot C$, $v=(A-B)\cdot C/\|A-B\|$, $g=e\cdot C>0$. Then
$$
 n=\frac{m+w e}{\sqrt{1+w^2}},\quad w=\frac{q-s}{g},\quad d=\frac q{\sqrt{1+w^2}} .
$$
The circumcenter is across $AB$ precisely when $w<0$.

* On a strong side $t\ge a$, the sign implies $1+t<(A+B)\cdot C\le2b$. Thus $q>.858$, $s\le b/\sqrt p<.927$ and $|v|\le (2b-1-a)/\sqrt{4(1-b)}<.128$. Hence $g>.35$, $|w|<.20$ and $d>h$.
* On an inserted side, write $w'$ for the slope in the adjacent triangle, with the opposite normal $-e$. The fourth-vertex support inequality gives $w+w'\ge0$ by substitution. If $w<0$ then $w'\ge |w|$ so the other height is at most $d$. Its circumcenter lies inside that triangle or across a strong side, giving the required lower bound.

Consequently, on each face $F$ of $T$, with $G_F$ its three-by-three Gram matrix,
$$
 G_F-h^2\mathbf1\mathbf1^T\succeq0.
$$
Indeed subtracting $d^2\mathbf1\mathbf1^T$ gives the Gram matrix of the three projections perpendicular to $n$. In particular **every edge has product at least $l$**, and every face has at least two strong edges. The chosen diagonal need not be the shorter diagonal.

## 4. A short cycle cannot separate

This part avoids both an enumeration of nontriangular contact maps and the topological issue that an arbitrary choice of a diagonal could create a separating triangle.

Take three vertices $A_i$ joined in $T$. A particle $X$ on the small side of their triangle is the direction of $v=\sum_i\alpha_i A_i$ with $\alpha_i\ge0$, $\sum_i\alpha_i=1$. Then $\|v\|=X\cdot v<b$ and
$$
 l+(1-l)\alpha_i\le A_i\cdot v < b^2,\qquad
 \alpha_i\le r=(b^2-l)/(1-l).
$$
Here $1/3<r<1/2$. For two such particles, use another probability vector $\beta$ with the same bound. The minimum of $\alpha\cdot\beta$ is attained at vertices of the two truncated simplices, which are permutations of $(r,r,1-2r)$. Thus
$$
 v\cdot v'\ge l+(1-l)\left(r^2+2r(1-2r)\right)>b^3 .
$$
This contradicts $X\cdot X'<b$ and both norms below $b$. There is at most one particle inside. A single one could have only the three corners for neighbors, contradicting minimum degree four. Hence **every 3-cycle in $T$ is facial**. The triangles are nondegenerate since the new diagonals lie in the open faces and the original arcs have no interior vertices.

For clarity, $T$ is 4-connected. The neighbors of a vertex form a cycle in their circular order. A path through a deleted vertex can be rerouted along its link, even when one other vertex is missing. This rules out cuts of size one and two. If three vertices disconnect, fix one of them. The other two must separate its link, since after deleting just those two the graph is connected. By doing this for all three, they must be pairwise adjacent. They make a face, so the two are consecutive in the link, a contradiction.

## 5. Degree and incidence restrictions

Write $d_i$ for the original degree, $D_i$ for the completed degree, and $r_i=D_i-d_i$ for the number of inserted edges incident at $i$. There are at most six insertions. No two share a triangle. Thus $r_i$ is at most the number of quadrilateral sectors at $i$, itself at most $d_i$. For $d_i=7$ it is at most one by the link certificate.

For $d_i=6$ at most three sectors can be quadrilateral. Indeed the endpoints spanning a quadrilateral sector are nonadjacent. Its angle exceeds $\beta=\arccos(a/(1+a))$ by the cosine rule. Every sector also has angle greater than $\pi-2\beta$. To see this, maximize
$$
 \frac{b-uv}{\sqrt{(1-u^2)(1-v^2)}}
$$
on the square $[a,b]^2$. The derivative in $u$ has the sign of $bu-v$, so it suffices to check corners in each coordinate. Each gives less than $1-2(a/(1+a))^2$. For a nonedge replace $b$ by $a$ in the numerator, giving the maximum $a/(1+a)$ at $u=v=a$. Four quadrilaterals would therefore consume more than $4\beta+2(\pi-2\beta)=2\pi$.

It follows that $4\le D_i\le10$. If $D_i=4$ all its edges are strong. Moreover
$$
 n_4(T)\le5,\qquad n_4(T)+\sum_i(D_i-6)_+\le n_4(G)+n_7(G)+2(60-m)\le17.
$$
This proves the filters in [screen.c](screen.c). Every nonedge in $T$ is a nonedge in $G$. Common-neighbor counts only increase under completion, so a nonedge with no common neighbors in $T$ has product below $.115$, and one with exactly one has product below $.435$. For subsequent work, each of the four rim sides of an inserted diagonal belongs to at most one contact triangle and hence has product above $.515$. If it belongs to none the stronger bound is $.626$.

These facts justify all assumptions of the [spectral comparison](../spectral/README.md). They do not imply that a completed candidate triangulation has all 60 of its edges in the contact graph.
