# Labelled exclusions on weak completion 12279

Assume the [four-family checkpoint](../continuation/README.md), including the exact [edge restrictions](../continuation/restrictions.json). Mesh IDs and edge endpoints use the original graph labelling. The energy ceiling is $U=185.28753615$.

A specific edge can be declared weak for the purpose of contradiction. The four rim edges of its two incident faces are then strong. At an endpoint of completed degree five, every other spoke is also strong since contact degree is at least four. These two rules let us shrink product intervals and remove weak states before constructing the moment comparison.

## Testing fixed edges

Let $W$ be the set of specified weak edges, $B$ a set of specified strong edges and $S$ a set required to contain at least $k$ insertions. Restrict the verified graph automorphisms to those carrying each of these three sets to itself. For any one realization obeying this branch, average its relabellings under the smaller group. No symmetry of the point coordinates is assumed. The checker uses only prior contacts preserved by the subgroup, with the rim and contact-degree consequences above. Every pair interval and every incidence weight is recomputed in these labels.

Write $m_e$ for the probability of a weak designation in this average. Then $m_e=1$ for each $e\in W$, and $\sum_{e\in S}m_e\ge k$, where the sum runs over individual edges. For nonnegative $p,q$, the expression

$$
 E+p\sum_{e\in W}(1-m_e)+q\left(k-\sum_{e\in S}m_e\right)
$$

is at most $E$. Use this expression in the [two-face comparison](../geometry/README.md). Arbitrary nonnegative prices are valid, so a fixed price can be included directly in the objective during the search. No equality on a face measure needs to be imposed numerically. The [exact check](check_fixed.py) subtracts each positive matrix contraction, adds the price terms in the same integer units and charges every nonconstant residual by its absolute coefficient. Only a strictly verified floor above $U$ excludes a branch.

A contradiction for one labelled branch also applies to every image under the **full** graph automorphism group. For example, on 12279 the image set of $(0,3)$ is $(0,3),(4,5),(15,20),(16,21)$. Each must therefore be strong if the witness for $(0,3)$ passes.

| Branch | Group used | Degree | Verified lower bound rounded down |
|---|---:|---:|---:|
| [Weak (0,3)](proofs/fix3.qx) | 1 | 4 | 185.2881482259137329 |
| [Weak (0,2)](proofs/fix2d6.qx) | 1 | 6 | 185.2885273580489084 |
| [Weak (3,9) after the first two exclusions](proofs/fix39.qx) | 1 | 6 | 185.2887564751972112 |

The first two branches have no additional count condition or prescribed strong edge. For the third branch take the eight images of the first two excluded weak positions as the prescribed strong set. The checker verifies each prerequisite by explicit group action. The [last singleton test](../sparse22/TWO.md) subsequently closes this mesh.

## Replay and proposal

From the `Certificates` directory on Worldstream with the environment in the [handoff](../README.md), run

```bash
python3 -B inequalities/structure.py
python3 -B inequalities/check_spin.py inequalities/proofs/spin8.qx
```

The [verification record](logs/structure.log) gives the rational floors and both finite counts. It assumes the earlier continuation restrictions.

The search is separate from replay. For a numerical trial, use a fresh output directory and one BLAS thread per worker.

```bash
export OUT=$(mktemp -d)
SCRIPT=fixed REQ=0-3 D=4 BITS=26 bash inequalities/probe.sh 12279 fix3
python3 -B inequalities/check_fixed.py "$OUT/fix3.qx"
SCRIPT=fixed REQ=0-2 D=6 BITS=26 PRICE=.14 bash inequalities/probe.sh 12279 fix2d6
python3 -B inequalities/check_fixed.py "$OUT/fix2d6.qx"
SCRIPT=fixed REQ=3-9 D=6 BITS=27 PRICE=.14 \
  BAN=0-2,4-12,14-15,17-21,0-3,4-5,15-20,16-21 bash inequalities/probe.sh 12279 fix39
python3 -B inequalities/check_fixed.py "$OUT/fix39.qx"
```

The search omits triples with fewer than two mesh edges, as in the [previous sparse proposals](../continuation/SEARCH.md). The exporter restores their empty factors. The exact check uses the complete inherited moment list.

## The remaining eligible edges

The three exclusions and their images force twelve more contacts, leaving twelve eligible edges on this mesh. They span two disjoint isomorphic trees and eight isolated vertices. Each tree has six edges. The following rows list each tree edge once.

| First tree | Second tree |
|---|---|
| $9$ to $10,8$ | $13$ to $6,19$ |
| $10$ to $4,18$ | $6$ to $0,7$ |
| $8$ to $1,15$ | $19$ to $11,21$ |

The isolated vertices are $2,3,5,12,14,16,17,20$. Each must have exactly five genuine contacts. The [graph audit](structure.py) checks this description against the three verified exclusions. Eligibility is a necessary condition for insertion.

The [global second moments](GLOBAL.md) and [cubic tensors](SPIN.md) give a certified floor of $185.2786405966293414$ using the first two exclusions.

## Marking counts by a generating function

Each eligible edge belongs to exactly one of the four vertices $8,10,6,19$. At each such vertex, use the three possible weak positions $A,B,D$ listed below. The last column gives the set of opposite corners of the incident face pairs. The [audit](structure.py) checks this table and the group action.

| Vertex | Other endpoint of $A$ | Other endpoint of $B$ | Other endpoint of $D$ | Opposite corners |
|---:|---:|---:|---:|---|
| 8 | 15 | 1 | 9 | $2,7,16$ |
| 10 | 4 | 18 | 9 | $3,11,17$ |
| 6 | 0 | 7 | 13 | $1,5,14$ |
| 19 | 21 | 11 | 13 | $12,18,20$ |

The three other endpoints at each vertex are pairwise nonadjacent. Each of the four vertices has completed degree six, so at most two of its three listed edges may be inserted. This gives seven states per vertex. The opposite corners in each row occur in the three possible pairs. The four triples partition the twelve vertices of completed degree five. Each such corner can therefore have at most two quadrilateral sectors as an opposite corner and at most one more as a weak endpoint. Each degree-six vertex has sectors only as a weak endpoint, at most two. The sector restrictions thus hold automatically. No triangular face contains two eligible edges, since this would require two adjacent endpoints from the same row or a triangle through the common endpoint of the two $D$ edges. In the latter case the two other endpoints would be $8,10$ or $6,19$, which are nonadjacent.

Let $t$ count insertions and $z$ count final vertices of contact degree four. Position $B$ lowers a degree-five endpoint to four. Choosing two edges lowers the listed vertex to degree four. If both $D$ edges of the same tree are inserted, the common endpoint also reaches degree four. The $A$ endpoints remain of degree at least five.

Write $P,R$ for the single-row polynomials with $D$ absent and present, respectively. Their terms are the seven possible states.

$$
 P=1+t+tz+t^2z^2,\qquad R=t+t^2z+t^2z^2.
$$

Put $H^{[2]}=H(t^2,z^2)$ and define

$$
 F=P^2+2PR+zR^2,\qquad G=P^{[2]}+zR^{[2]}.
$$

Here $F$ describes one tree. The group acts on the four rows by the identity and the three double transpositions, preserving edge types. The identity has polynomial $F^2$. Swapping the two rows in each tree has polynomial $G^2$. Each of the two involutions exchanging trees has polynomial $F^{[2]}$. For every polynomial subtract the same expression with $P$ replaced by $t+t^2z^2$ and $R$ by $t^2z$, since the [earlier restriction](../continuation/README.md) excludes four $A$ insertions. Retain coefficients with $1\le\deg_t\le6$ and $\deg_z\le5$ (at most four for one insertion). Burnside's lemma gives the following counts of markings in the resulting cover.

| Count | 1 | 2 | 3 | 4 | 5 | 6 | Total |
|---|---:|---:|---:|---:|---:|---:|---:|
| Labelled | 12 | 66 | 216 | 458 | 636 | 460 | 1,848 |
| Orbits | 3 | 21 | 54 | 125 | 159 | 121 | 483 |

If a separate comparison establishes **at most one $D$ insertion**, replace the identity polynomial by $P^4+4P^3R$. Every nonidentity element pairs up the four $D$ positions, so no $D$ can be inserted in a fixed marking. Each nonidentity polynomial becomes $(P^{[2]})^2$. Apply the same four-$A$ subtraction and degree limits. This gives 893 labelled markings and 230 orbits, with orbit counts $3,18,41,71,67,30$ in increasing order of insertion count. The polynomial check verifies this last implication conditionally. It supplies no energy proof of the additional $D$ restriction.

If there is also **at most one $B$ insertion**, there are at most five insertions in total. With $j$ chosen $A$ positions there are eight ways to add just one $B$ or $D$. There are $16-j$ ways to add both, since they cannot both lie in a row already containing $A$. At most two rows can lose two edges, and at most one degree-five endpoint loses a contact. The degree-four cap is automatic. The identity polynomial for nonempty markings therefore reduces to

$$
 -1+\sum_{j=0}^{3}\binom4j t^j\big(1+8t+(16-j)t^2\big).
$$

Every nonidentity element can fix only markings consisting of one of its two pairs of $A$ positions. Its polynomial is $2t^2$. The 346 labelled choices give **88 orbits**, with counts $3,15,28,29,13$ for one through five insertions. This implication uses both separate orbit restrictions as hypotheses.
