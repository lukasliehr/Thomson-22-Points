# Four-point compatibility on a completed Thomson mesh

## Statement and hypotheses

Let $U=185.28753615$. Consider a hypothetical global minimizer on $S^2$ and a completed mesh $T$ handed to this calculation by [the preceding reduction](../next/RESULT.md). All products are $t_{ij}=x_i\cdot x_j$, with $x_i\in\mathbb R^3$ unit vectors. Use the existing [face completion](../maps/GEOMETRY.md), [common-neighbor bounds](../structure/README.md) and [degree restrictions](../degrees/README.md). Throughout, a label is a vertex of a fixed graph, and all decimal constants are rational.

There are 60 mesh edges. Put $a=.475$, $b=.795$, $l=.334978$, $r=.515$, $s=.626$. At least one edge in the weak branch is an inserted diagonal, at most six are inserted. Strong, weak and weak-rim product intervals are respectively $[a,b]$, $[l,a]$ and $[r,b]$. No face has two weak sides. Every 3-cycle is facial. The two opposite corners of an edge are distinct and lie on opposite sides of its great circle. No symmetry of the point tuple is assumed.

The new rows in [the checker](verify4.py) are added to the [labelled moment comparison](../next/hybrid/README.md). We recall why this works. Randomly relabel one putative realizing tuple and all its weak designations by a uniform graph automorphism. The new variables are expectations under this finite probability distribution. Thus a pair or triple function equals its image in expectation with arguments permuted accordingly. We keep degree-19 univariate Chebyshev moments and mixed moments on triples of total degree four or higher. At every mesh face we keep separate partial moments for the all-strong state and each possible position of a weak edge. The exact conditional construction and energy minorant are in the [original derivation](../next/candidate/README.md).

The new comparison can exclude an entire completed graph with all assignments of inserted diagonals at once. Allowing extra moment variables and omitting positive forms leaves a valid lower bound. In particular **any collection of the four-label tests below is legal**. This gives a way to control proof size.

## 1. Keeping the geometry of four labels

For a mesh edge $AB$ let $C,D$ be the two opposite vertices. Generally take any ordered quadruple $H=(x_0,x_1,x_2,x_3)$ of distinct labels. Put
$$
 G_{ij}=x_i\cdot x_j,\qquad
 K_{ij,kl}=G_{ik}G_{jl}-G_{il}G_{jk},\qquad i<j,\ k<l.
$$
The second matrix is indexed by the six unordered pairs in lexicographic order, including pairs which are nonedges of the mesh. The first is a Gram matrix of four vectors in three dimensions. The second is a Gram matrix of the six cross products $x_i\times x_j$, by the vector product identity. In particular
$$
 \det G=0,\qquad G\succeq 0,\qquad K\succeq 0. \tag{1}
$$

Normalize the six products separately to coordinates $z_e$ in $[-1,1]$ using the [pair bounds](../next/hybrid/README.md). Let $v$ consist of 1 and the six $z_e$. Let $u$ consist of the 28 tensor Chebyshev monomials of total degree at most two on the six coordinates. An arbitrary configuration satisfies all of
$$
 uu^T\succeq0,\qquad (1-z_e^2)vv^T\succeq0,
 \qquad G\otimes vv^T\succeq0,\qquad K\otimes vv^T\succeq0 . \tag{2}
$$
Indeed, the last two are Gram matrices of the vectors $v_p x_i$ and $v_p(x_i\times x_j)$, respectively. Their orders are 28 and 42. Every entry has total degree at most four. The size of either block is independent of the total number of particles. They constrain joint variation of the products, which is not captured by imposing only the average determinant identity.

The stronger version replaces or augments the third matrix in (2) by
$$
 (1\pm z_e)\,G\otimes vv^T\succeq0. \tag{3}
$$
Both signs on even one coordinate imply the unweighted form by addition. A further optional order-70 block uses the ten symmetric traceless tensors
$$
 B_{ij}=\tfrac12(x_ix_j^T+x_jx_i^T)-\tfrac13 G_{ij}I_3,\qquad i\le j.
$$
The Gram entries of $v_p B_{ij}$ for the Frobenius inner product are
$$
 v_pv_q\left[\tfrac12(G_{ik}G_{jl}+G_{il}G_{jk})-
 \tfrac13 G_{ij}G_{kl}\right]. \tag{4}
$$
The factor $1/3$ uses the ambient dimension. This block also has degree at most four. The file format records the selected forms. The ordinary first and second compounds use codes `1` and `2`, and the two optional forms (3) and (4) use `A` and `T`.

### A sign which is lost on taking just the determinant

Suppose $012$ and $013$ are mesh faces, with common side $01$. Let $d_{ijk}=\det(x_i,x_j,x_k)$. Their signed volumes satisfy $d_{012}d_{013}<0$. By the Cauchy–Binet identity the cofactor with zero-based row 2 and column 3 deleted, including its sign, equals $-d_{012}d_{013}$. Each squared volume is $1+2tuv-t^2-u^2-v^2$ for the three face products. Separate concavity puts its minimum at a corner of one of
$$[a,b]^3,\qquad[l,a]\times[r,b]^2$$
up to a permutation. The rational corner test in `lowdet()` gives a strict lower bound $.047$ in both boxes. Consequently
$$ -\det G[\{0,1,3\},\{0,1,2\}]\ge .047. \tag{5} $$
The checker requires both facial adjacencies before using this sign. Formula (1) does not by itself choose the correct side.

### Which moments are shared

Index a monomial by the six nonnegative Chebyshev exponents. The union of the endpoints of its positive-exponent pairs is its support. A support of size two uses the corresponding pair moment already in the comparison. A support of size three uses the existing triple moment on every mesh face, and through a chosen order on other triples. The checker identifies the appropriate permutation by following the verified graph automorphism. Every remaining monomial is allotted its own variable on this patch. Even when two patches could share more entries, this weaker identification is sound because the actual moments still specialize all copies correctly. All independent moments have absolute value at most one.

Write $D(z)=\det G(z)=\sum d_e T_e(z)$, where $T_e$ denotes the tensor Chebyshev monomial. One four-label coefficient $d_p$ is nonzero, for example from the product of two squared disjoint off-diagonal entries. The numerical model can remove this variable by substitution. The verifier instead forms all coefficients first. If the remaining energy expression has coefficient $c_p$, subtract $(c_p/d_p)D$ from it. This identity is pointwise exact and the modified coefficient is zero. Any nonzero four-label pivot works. The verifier chooses its own pivot by exact arithmetic.

## 2. A stronger edge decomposition

For a strong edge $e$ let $h_e$ count the incident faces in which another side is weak. It has exactly $2-h_e$ surviving common contact neighbors. Thus its lower product bounds for $h_e=0,1,2$ are $a,r,s$. The states of one mesh edge are
$$ W,\quad S_0,\quad S_1,\quad S_2, $$
where $W$ means weak and $S_j$ means strong with $h_e=j$. These events partition the orbit distribution. They have supports $[l,a]$, $[a,b]$, $[r,b]$ and $[s,b]$ in the actual product variable. The supports may overlap because the states are events about edges, not bins inferred from the product.

For an arbitrary polynomial $p$ of degree at most four in this one variable write $M(p)$ for its full expectation, $W(p)$ and $S_j(p)$ for the corresponding partial expectations. The existing face moments give
$$ R(p)=\sum_{F\supset e} \mathbb E[\mathbf1_{\{F\text{ has a different weak side}\}}p(t_e)]
       =S_1(p)+2S_2(p). $$
In representative coordinates each incidence is weighted by the face orbit size divided by the edge orbit size. It follows that
$$
 S_1=R-2S_2,\qquad S_0=M-W-R+S_2. \tag{6}
$$
Only $S_2$ needs new low-order edge moments. These identities hold through degree four, including the masses. The simpler two-state version keeps just $W$ and $M-W$.

For each state use its own normalized coordinate $x$ and extend the corresponding partial moments through degree 19. For each sign impose positivity of the order-ten matrix
$$ \mathbb E[\mathbf1_{\text{state}}(1\pm x)\,v_9(x)v_9(x)^T],\qquad
v_9=(T_0,\ldots,T_9). $$
A missing state can have all moments zero. For degrees above four, the unconditional moments in the energy and all Gram forms are *sums* of those same partial moments transformed back to the full interval. This prevents a different high-order distribution from being used to lower the energy. The [change of coordinates](shells.py) applies $T_{j+1}=2xT_j-T_{j-1}$ after the affine substitution. In the exact check all coefficients here are rational. Each newly retained moment is still the expectation of an indicator times a function of absolute value at most one.

## 3. Other forms and acceptance

The six signed angle supports, angular Delaunay inequality, optional restrictions on lost paths of nonedges, and matrix restrictions on strong rims and weak slopes are detailed in [the conditional calculation](CONDITIONAL.md). The angle tables are rebuilt with Arb enclosures and rational Bernstein transforms, and multiplied with the same conditional face moments. The [earlier proof](../next/charts/README.md) derives the angular identity from the chosen diagonal. One-sided supports can be loose without threatening validity.

For each applicable positive matrix form $A(m)$, where $m$ is the list of moments, subtract $\langle YY^T,A(m)\rangle$ from the pair-energy minorant. The dyadic factor $Y$ may have arbitrary entries. After using (1) and collecting identical moments, the remaining expression is $B+\sum c_jm_j$. It suffices to check
$$ B-\sum_j |c_j|>185.28753615. $$
The arithmetic of the contraction and final test is rational. Search convergence, stopping margins, estimated matrix ranks and BLAS results play no role in this test. All graph transfers are by explicit matrix relabelling. The [replay](replay.py) checks the source digests and the ordered residuals. The [last ten certificates](../../AnalyticArguments/PROOF.md) complete the subsequent reductions.
