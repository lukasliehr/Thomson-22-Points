# Four disjoint cells for the 22-point problem

The [next argument](TWO.md) reduces these four cells to two, with one remaining completion. The [final proof](../../AnalyticArguments/PROOF.md) closes both markings.

Assume the [four-family checkpoint](../continuation/README.md), or replay its necessary comparisons directly from the [nine-family checkpoint](../finish9/README.md). Write $G$ for the graph of products at least $a=.475$, $T$ for a [geometric completion](../maps/GEOMETRY.md), and $W=T\setminus G$ for its inserted diagonals. The energy cut is $U=185.28753615$. The reference and all cases with $W$ empty have already been treated. The remaining lists are necessary conditions. Existence of a stationary realization of a listed case is open.

## A common contact graph

**Theorem.** After a relabelling, the contact graph of every global minimizer contains the same [56 edges](frame.txt). Let $H$ consist of these edges. It has 32 triangular faces and four quadrilateral faces on disjoint sets of vertices. Every other contact is a diagonal in this table.

| Cell | First diagonal | Second diagonal | Reference | Competitor in common labels |
|---|---|---|---|---|
| 1 | $(0,6)$ | $(1,5)$ | first | first or empty |
| 2 | $(4,10)$ | $(3,11)$ | second | second or empty |
| 3 | $(8,15)$ | $(7,16)$ | second | first or empty |
| 4 | $(19,21)$ | $(18,20)$ | first | first or empty |

Thus a competitor has at most one contact outside the reference graph. In the template labels its graph is a **proper subgraph of 264**. It can still have a geometric completion on 12279. In that case cell 2 is empty in $G$ and the completion adds the *first* diagonal there. All height and supporting-plane checks refer to the actual completion. An abstract change of diagonal cannot transfer those inequalities.

Only 9 and 13 have degree six in $H$. Its other twenty vertices have degree five. With $k$ empty cells the contact graph therefore has
$$
|G|=60-k,\qquad n_5=12+2k,\qquad n_6=10-2k.
$$
All four corners of each empty cell have exactly five contacts. Every inserted diagonal joins two vertices of degree six in the completion. All cells have disjoint vertex sets, so there is no interaction to count twice. The reference has $k=0$.

The theorem already follows from the shorter `--shape` replay. [Further comparisons](TWO.md) reduce the [actual work list](open.tsv). Use [labels.tsv](labels.tsv) for permutations from the original rows to the common frame. The third column lists the deleted edges of 264 after relabelling. The fourth maps **old labels to new labels**.

## Proof of the reduction

The [first ledger](ledger.tsv) gives certified lower bounds rounded down. The proof uses the earlier [joint face comparison](../geometry/README.md), the [count rule](../continuation/README.md#restrictions-within-the-four-remaining-cases) and [labelled inequalities](../inequalities/README.md). Here is the logical form of each labelled test. Prescribe weak edges $L$, strong edges $B$ and at least $m$ weak edges in $S$. Use the subgroup preserving each of $L,B,S$ when averaging the point labels and their indicators. For the resulting weak probabilities $w_e$,
$$
E+p\sum_{e\in L}(1-w_e)+q\left(m-\sum_{e\in S}w_e\right)\le E,\qquad p,q\ge0.
$$
This uses linearity of expectation and the actual branch conditions. Subtract the nonnegative forms from the left side. Charge each free normalized moment by the absolute value of its remaining coefficient. If this rational lower bound exceeds $U$, every image of the branch under the full graph group is impossible. No point symmetry is needed.

The [runner](replay.py) makes a frozen copy of the contact hypotheses for each layer. A new named-edge test may use only proved contacts from earlier layers. A test of an empty orbit instead assumes all its edges strong. Its contradiction forces at least one insertion in that orbit. The [second ledger](cover.tsv) has different semantics. Each test there is a conditional implication applied only to the markings it covers. Each translated condition is $[L,B,S,m]$, applied by checking $L\subseteq W$, $B\cap W=\varnothing$ and $|S\cap W|\ge m$. The indices in this ledger start at zero **within each row** of [orbits.tsv](orbits.tsv).

### Removing 455 and 262

One [degree-ten bound](../close455/README.md) gives $E\ge185.2876854970609021$ on 455 after forty forced contacts. The old wheel and total-count cuts for this row can be discarded.

On 262 the eligible edges reduce to two pairs
$$
P=\{(2,3),(5,6)\},\qquad Q=\{(11,18),(15,21)\}.
$$
The two empty-orbit tests force an insertion in each. The earlier count restriction forbids all four. Thus there are four labelled choices with two insertions and four with three. The involution swaps both pairs and fixes none of these markings. The four tests in the [cover](cover.tsv) named `dual11`, `combo15`, `th1118` and `th23` cover one orbit each, in this order. The smallest certified floor of these four cases is $185.2876832808041343$. This completes the exclusion.

### Row 264

There are just seven eligible positions after the named and count tests. The involution swaps the columns of the following three pairs simultaneously. The remaining position $d=(8,15)$ is fixed.

| Pair | Left | Right |
|---|---|---|
| 1 | $(0,6)$ | $(6,13)$ |
| 2 | $(19,21)$ | $(3,9)$ |
| 3 | $(3,11)$ | $(11,19)$ |

The three count certificates prohibit taking both entries in any pair. The nonempty choices have generating polynomial $(1+t)(1+2t)^3-1$ with $t$ counting weak edges. Only $\{d\}$ is fixed by the involution. Hence there are 53 labelled possibilities and 27 orbits.

The three [cross-pair tests](cover.tsv) give a more useful description.

| Test | Forbidden pair of weak edges | Verified floor |
|---|---|---:|
| [left0](branches/left0.qx) | $(0,6),(3,9)$ | 185.2902785515001888 |
| [left3](branches/left3.qx) | $(0,6),(11,19)$ | 185.2877542892025359 |
| [corner](branches/corner.qx) | $(3,9),(3,11)$ | 185.2892841736200118 |

The bans in each test are already forced contacts or the unchosen mates in the two pairs. By the involution the reverse choices are forbidden as well. **All selected entries lie in one column.** Exchange columns to use the left one. The weak set is now any nonempty subset of the four distinguished diagonals of 264, including $d$ as the fourth option. This gives exactly $2^4-1=15$ possible marking orbits at this stage. Removing the four distinguished diagonals from 264 gives $H$.

### Row 12279

The [two trees](../inequalities/README.md#the-remaining-eligible-edges) have four positions each of types $A,B,D$. The four $A$ positions are the first diagonals in the theorem. The earlier cut gives at most three $A$. The count test for $D$ gives at most one $D$. The three pair tests for $B$ have images covering all six pairs of $B$ positions, so there is at most one $B$.

With $j$ selected $A$ positions there are eight ways to add just one $B$ or $D$. Of the sixteen ways to add both, $j$ would lower a vertex to degree three. The identity polynomial is therefore
$$
-1+\sum_{j=0}^3\binom4j t^j(1+8t+(16-j)t^2).
$$
The three nonidentity group elements act on the four positions by double transpositions. Each fixes only the two nonempty allowed pairs of $A$ positions. Burnside gives $(346+3\cdot2)/4=88$ orbits. The [independent counts](markings.tsv) give $4+27+88=119$ across the three rows before the cover.

If both $B$ and $D$ occur, send the unique $B$ edge to $(1,8)$. The four tests starting with `mix` exhaust the possible $D$ positions. With no $B$, the [isolated D test](branches/isolatedD.qx) and its images exclude any $D$. With no $D$, send a possible $B$ to $(1,8)$ again. Split according as $(19,21)$ is [inserted](branches/yes19-21.qx) or [a contact](branches/no19-21.qx). The respective floors $185.2886445452991576$ and $185.2876561474136275$ exclude both cases.

Only $A$ positions can now be weak. Their nonempty proper subsets have fourteen labelled choices and five orbits, with one singleton, three pairs and one triple. By transitivity move one insertion to $(4,10)$. The threshold graph is missing that edge, so it is contained in 264 and contains $H$. This proves the theorem.

## Consequences for all pairs

The [graph audit](contacts.py) checks the following table for the reference and the remaining contact graphs. The bounds follow from the [marked-pair theorem](../structure/README.md). The last two nonedge rows distinguish whether the two common neighbors are adjacent.

| Pair | Common contacts | Number | Product restriction |
|---|---:|---:|---|
| Contact in two triangles | 2 | $60-5k$ | $[.475,.795)$ |
| Quadrilateral side | 1 | $4k$ | $(.515,.795)$ |
| Nonedge | 0 | $81+2k$ | $<.115$ |
| Nonedge | 1 | $30+2k$ | $<.435$ |
| Nonedge across two triangles | 2, adjacent | $60-5k$ | $<.475$ |
| Quadrilateral diagonal | 2, nonadjacent | $2k$ | $<.475$ |

In particular there are $270-10k$ paths of length two with the endpoints unordered, by summing $\binom{d(v)}2$. Of these $120-6k$ come from triangles. Each contact in two triangles gives the opposite nonedge, and each unfilled quadrilateral gives two nonedges with nonadjacent common neighbors. The finite check verifies there are no other cases with two or more common neighbors. The counts for one and zero common neighbors follow by subtraction.

## Reconstruction

The [41-contact chart](chart.tsv) starts at $(0,3)$ and places each new vertex from products against two parents, always on one of the 32 common triangular faces. The [oriented inverse](../fourth/CHART.md#2-analytic-inverse) applies after at most one global reflection. This chart works for the reference as well.

For stationary configurations the [33-product theorem](../inverse22/v33/README.md) suffices. Its first product $t_{8,15}$ separates the reference from the competitors. All other measured edges belong to $H$. The four omitted points are determined by their force equations, with a bound on the error in terms of trial force residuals. The [35-product alternative](../inverse22/README.md) requires only 290 boxes in its multivariate Bernstein tests. Neither reconstruction is an energy exclusion.

## Reproducibility

The [handoff](../README.md) gives the arithmetic entry points and current residual cases. The [verification record](VERIFICATION.md) distinguishes the measurements, the structural theorem and the final comparisons. [contacts.tsv](contacts.tsv) groups the markings by isomorphism of the actual contact graph. To compute a canonical form, repeatedly split vertex classes by counts of neighbors in each class. If any class remains nonsingleton, select the smallest such class by size and class order, and try every distinguished vertex in it. Take the least adjacency list at the leaves. An isomorphism maps this tree to the corresponding tree of the other graph. The output also gives explicit edge-preserving bijections to each first representative. Graph isomorphisms alone give no transfer of the additional completion hypotheses.
