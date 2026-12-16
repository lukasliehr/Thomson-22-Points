# Two cells and a distance obstruction

> This is the intermediate reduction to two markings. Both are excluded in the [last step](../../AnalyticArguments/PROOF.md).

The [four-cell proof](README.md) and the additional [labelled cover](cover.tsv) leave one possible competing triangulation, row 264 in the original [weak stream](../families/weak-open.g6). There are exactly **two remaining marking orbits** in the [work list](open.tsv). These are necessary conditions. The last comparisons exclude each of them.

## One mesh

Use the common labels and put
$$
A=(3,11),\qquad B=(8,15),\qquad K=T_{264}\setminus\{A,B\}.
$$
Then $K$ has [58 contacts](common58.txt), 36 triangular faces and two disjoint quadrilateral cells with vertex sets $\{3,4,10,11\}$ and $\{7,8,15,16\}$. The reference graph is $K\cup\{A,(7,16)\}$. The [labellings](two.tsv) give the following conclusion.

**Every competing contact graph is a proper subgraph of the reference.** One specified contact $(7,16)$ is always missing. The only other contact that can be missing is $A$. The geometric completion always inserts $B$ in the first of these missing positions. Consequently $t_{8,15}\in[.334978,.475)$ throughout the residual problem. The only unresolved flag says whether $A$ is a contact.

| Insertions on 264 | Contact graph | Numbers of points of degree five and six | Energy floor |
|---|---|---|---:|
| $B$ | $K\cup\{A\}$ | 14 and 8 | [185.2840895078812939](bounds/oneD10.qx) |
| $A,B$ | $K$ | 16 and 6 | [185.2858289003518817](bounds/double8.qx) |

These are downward-rounded rational comparisons on the specified cases. Taking the minimum with the [reference energy](../local/LOCAL.md) gives $185.28408950788<E_{22}<185.28753614931$.

Here is the arithmetic after the four-cell theorem.

* On 12279 the five possible weak orbits have sizes $1,2,2,2,3$ when measured by their numbers of insertions. The certificates [site1](branches/site1.qx), [site2](branches/site2.qx) and [site4](branches/site4.qx) exclude two pair orbits and the triple. The remaining pair $(0,6),(19,21)$ has [floor](branches/opp10.qx) $185.2877917136470596$. The [singleton comparison](branches/liftS.qx) gives $185.2875446841326313$, more than $.00000853$ above the cutoff. Transitivity covers all singleton choices.
* On 264 there are fifteen nonempty subsets of $(0,6),A,B,(19,21)$ after the column choice. The last four-insertion case is [full1](branches/full1.qx). The four triples are excluded by full3, full4, exact0 and exact1. Five pairs are excluded by exact2, exact3, exact4, lift5 and lift6. The singleton tests alone0 and alone1 rule out the first and fourth sites. The [ledger](cover.tsv) gives the translated conditions, including which count and contact assumptions are used. Its original labels can differ from the displayed labels by the column swap.

Forcing a named set of weak edges by a numerical price can lose precision when the other weak states have almost zero mass. To raise a price by $\Delta$, a face whose other sides are strong supplies the all-strong Gram entry $1-w_e$. Adding $\Delta$ to its diagonal multiplier absorbs the objective change $\Delta(1-w_e)$ exactly. This gives another starting point for the search. Only the independently checked new inequality can increase the bound.

### Eliminating the last singleton outside the reference graph

The preceding comparisons still allow $W=\{A\}$. Here $B$ would be an extra contact. The [exact-state certificate](branches/onlyA.qx) excludes this case at $185.2876392022216475$. The following identity is also used for both floors.

The [edge decomposition](../third/shells.py) splits an edge into its insertion event and the three contact events with zero, one or two incident triangles containing another inserted edge. Once every edge is classified, every relabelling in the averaging subgroup preserves the marking. For each mesh edge exactly one of its possible events occurs. Every weighted moment of every other event is therefore **zero**, in every polynomial basis. This applies in particular to the high-degree auxiliary moments of intervals of zero mass.

The [checker](../inequalities/check_fixed.py) first verifies that the named insertion set and the known or branch-implied contacts partition all 60 edges. It computes the event from the two incident faces, checks the corresponding interval, and reads the exact affine forms for the other events. If such a form is a single nonzero multiple of one free moment, that moment is zero. Only then can its residual charge be omitted. This removes 2,115 coefficients in the singleton test. With the same factors, charging every absent-state moment at unit magnitude instead gives just $185.2845224549656018$. The improvement comes from the exact event identity. Changing a numerical tolerance plays no role.

**Strict choice of diagonal.** Each inserted diagonal has strict supporting-plane inequality against the opposite corner. Otherwise all four points would be coplanar and the alternate filling would also be a valid [completion](../maps/GEOMETRY.md). Flipping $A$ gives 12279, already excluded. Flipping $B$ gives the [reference triangulation](../third/reference/README.md) with at least one insertion, also excluded. The argument keeps any other inserted diagonal unchanged. Thus a surviving physical configuration cannot lie on a Delaunay tie in either cell.

## Thirty-three actual contact measurements

In the above labels, the **same 33 contact products** suffice to determine any global minimizer up to an orthogonal transformation, including when comparing a competitor to the reference. This assertion is about uniqueness from data. It supplies no existence or optimality result for arbitrary data.

Start with $t_{0,2}$. For each of the first sixteen rows $(v,i,j)$ of [placement.tsv](placement.tsv) take $t_{vi},t_{vj}$. All these pairs belong to $K$. With a consistent choice of reflection, every indicated determinant is positive on both triangulations. The [placement formula](../fourth/CHART.md#2-analytic-inverse) recovers eighteen vertices. Taking the four additional rows instead gives a direct 41-contact construction without stationarity.

The remaining four points satisfy the hypotheses of the [force comparison](../inverse22/v33/README.md#2-comparing-two-force-sums). The [finite check](two.py) verifies the positively oriented cycles below. Each point has five fixed contact neighbors in $K$.

| Omitted point | Boundary in cyclic order | Other omitted point possibly sharing a neighbor |
|---|---|---|
| 1 | $0,6,7,8,2$ | 15 |
| 10 | $3,9,17,18,11,4$ | 12 |
| 12 | $4,11,19,13,5$ | 10 |
| 15 | $7,14,20,21,16,8$ | 1 |

The first and third cycles are links. The second contains the star of 10 and the triangle $(11,4,3)$ on the reference and 264. The fourth contains the star of 15, with the triangle $(16,8,7)$ added on the reference. Each cycle bounds the same disk in any two realizations agreeing on the placed vertices. The second position of an omitted vertex lies in some closed triangle of its disk in the first realization. Its product with some corner exceeds $.817$ by the face-height bound. All placed corners have product below $.795$ by separation in the second realization. Consequently the two positions of the omitted vertex have product greater than $.817$.

The omitted points are pairwise nonadjacent. Each sees two of the others at product below $.115$ and the remaining one below $.475$. Each has at least twelve fixed nonneighbors, four selected contacts and a further contact, leaving one fixed point unrestricted. This is precisely the multiplicity budget of the force comparison. If $d$ is the greatest displacement of an omitted point between two completions, a maximizing index $i$ with $d>0$ would satisfy
$$
(x_i-x_i')\cdot(G_i(X)-G_i(X'))>.02d^2.
$$
Both forces vanish at stationarity. Hence $d=0$. The proof uses the same polynomial and interval tests as the earlier 33-product result and eliminates the need for any exceptional noncontact measurement.

## Distance from the candidate

Write $P$ for the reference in these labels, $X$ for a competitor, and $\delta$ for the Euclidean norm of the **unordered** Gram-product differences. Align by orthogonal Procrustes and put $D=\sum_i\|x_i-p_i\|^2$. The [alignment identities](../local/LOCAL.md#alignment-and-the-pair-comparison) imply, with $\rho=22/3$,
$$
\delta^2\ge \rho D-D^2/2,\qquad \delta^2\ge\rho D/3.
$$
The first lower bound is increasing through $D=\rho$. For larger $D$ the second suffices. We obtain the following strict lower bounds in the common labels.

| Weak set | $D$ exceeds | $\delta$ exceeds |
|---|---:|---:|
| $B$ | .025319 | .4305 |
| $A,B$ | .032578 | .4882 |
| $A$ alone, already excluded | .033731 | .4967 |

For a pair whose product changes from $t$ to $u$, apply Cauchy–Schwarz to the sum and the difference of the two vectors. The sum of their squared displacements is at least
$$
4-2\sqrt{(1+t)(1+u)}-2\sqrt{(1-t)(1-u)}.
$$
This increases as the angular separation departs from its initial value. Losing $(3,11)$ or $(7,16)$ costs more than $.007259$ each, and gaining $(8,15)$ costs more than $.019213$. These three pairs are vertex-disjoint. This proves the last row.

### A small-circle inequality

Suppose $B$ is weak. It suffices to consider $D<.034$. The reference matrix with rows $p_0,p_3,p_4$ has squared least singular value greater than $.034$. Thus the orientation of that face is preserved under the alignment, since a singular matrix cannot be reached by a perturbation with squared Frobenius norm below $.034$. Its determinant is negative. The mesh orientation gives $\det(x_8,x_{15},x_7)>0$.

Put $F(X)=\det(x_8-x_{16},x_{15}-x_{16},x_7-x_{16})$. The reference has $F(P)<0$. On a weak $B$ the supporting plane of $8,15,7$ has unit normal $n$, positive height $h$ and $n\cdot x_{16}\le h$. Consequently
$$
F(X)=\det(x_8,x_{15},x_7)(1-n\cdot x_{16}/h)\ge0.
$$
Along the four simultaneous shorter arcs from the reference to the trial positions, $F$ must vanish. Every chord displacement from its start is nondecreasing along such an arc. A lower bound on squared displacement to coplanarity for these four points therefore applies to the final four as well.

Here is a general test for four unit rows $p_i$ in that order. At coplanarity, write $n\cdot y_i=h$ for a common unit normal, and put $u_i=n\cdot p_i$. For any positive weights $k_i$,
$$
2p_i\cdot y_i\le 2hu_i+2\sqrt{1-h^2}\sqrt{1-u_i^2}
\le 2hu_i+k_i(1-h^2)+(1-u_i^2)/k_i .
$$
Sum and minimize the resulting quadratic in $h$ over the whole real line. Writing $s=\sum_i p_i$ as a column, this gives
$$
\sum_i\|y_i-p_i\|^2\ge 8-\sum_i(k_i+1/k_i)
 +n^T\left(\sum_i\frac{p_i p_i^T}{k_i}-\frac{ss^T}{\sum_i k_i}\right)n.
$$
The weights $(1.1244,1.1244,.8754,.8632)$ make the right side greater than $.025319$ for every unit $n$. This takes a single three-by-three positive-definiteness check. If $A$ is also weak, add its disjoint pair cost. The [interval calculation](distance.py) verifies the pair costs, orientation, both matrix tests and all three conversions to Gram distance. No subdivision of the sphere is needed.

These are exclusions of a neighborhood in the specified labels. They give a quantitative separation from the candidate even before invoking its strict local basin. A proof still has to rule out the remaining low-energy stationary configurations outside that neighborhood.

## Six local inequalities using only the guaranteed contacts

The full Gram distance includes uncertain diagonals and distant pairs. A second obstruction uses only products on $K$. Write $e_{ij}=t_{ij}(X)-t_{ij}(P)$. The following lower bounds on the **Euclidean norm of the 58 contact differences** are independent of the preceding small-circle argument.

| Weak set | Norm exceeds | Centers used |
|---|---:|---|
| $B$ | .04327 | 8 and 15 |
| $A,B$ | .0612 | 8, 15, 4 and 10 |
| $A$ alone, already excluded | .0687 | 4, 7 and 16 |

For each center $v$ take the five neighbors $j_0,\ldots,j_4$ in the order given by [stars.py](stars.py). The four intervening triangles are common faces. Their five spokes and four links are nine edges of $K$. Put $u_i=t_{v,j_i}$, $w_i=t_{j_i,j_{i+1}}$ for $0\le i<4$ and $w_4=.475$. Define
$$
F=\sum_{i=0}^4\alpha(u_i,u_{i+1\bmod5},w_i)-2\pi,\qquad
\alpha(u,z,w)=\arccos\frac{w-uz}{\sqrt{(1-u^2)(1-z^2)}}.
$$
The fifth angle tests the **contact threshold** for the pair closing the link.

* At 8 and 15 this pair is $(7,16)$, always missing on 264. At 4 and 10 it is $A$, missing when $A$ is weak. In either situation $F(X)<0$. Indeed the actual remaining sector is at least the unsigned angle from its true product, which exceeds the angle at the threshold. This remains true if there is another spoke in the sector.
* At 7 and 16 the closing pair is $B$. When $B$ is a contact the remaining sector is its triangle, so $F(X)\ge0$.

At the reference the signs are reversed. To quantify the necessary change write $\Delta=1+2uzw-u^2-z^2-w^2$. The derivatives are
$$
\partial_u\alpha=\frac{z-uw}{(1-u^2)\sqrt\Delta},\qquad
\partial_z\alpha=\frac{u-zw}{(1-z^2)\sqrt\Delta},\qquad
\partial_w\alpha=-\frac1{\sqrt\Delta}.
$$
Suppose the norm of the nine changes is at most $r$. Each coordinate stays within $r$ of its reference value. The minimum of $\Delta$ is attained at a corner by separate concavity. On the first four stars the two spoke derivatives are positive throughout this box. To decrease $F$, replace any increased spoke or decreased link by its reference value. This can only decrease $F$ further and reduces the norm. Use this smaller one-sided box for the derivative bounds. On the last two stars use the whole box.

Bound the absolute derivatives by extrema of the numerators and lower bounds on the denominators. Add the two contributions at each spoke, obtaining nine bounds $g_i$ in total. The [interval check](stars.py) gives $|F(P)|>r\sqrt{\sum_i g_i^2}$ for $r=.0306$ at each of the first four centers, $.042$ at 7 and $.045$ at 16. The mean-value inequality now precludes the desired sign. Thus each star requires a change of norm strictly greater than its radius. The nine-edge sets used **within each row of the table** are disjoint, checked directly from their labels. Sum their squared lower bounds.

For example, every competitor satisfies $\sum_{ij\in S_v}e_{ij}^2>.0306^2$ separately for $v=8,15$. Here $S_v$ consists only of those nine prescribed contacts. These are quadratic inequalities in measured products, so they can be used as test polynomials in a subsequent energy comparison.
