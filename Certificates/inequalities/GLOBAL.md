# Global second moments of the pair products

This is the second-moment part of the [cubic tensor calculation](SPIN.md) on row 12279. The [exact checker](check_global.py) uses the geometric reductions and earlier arithmetic verifiers. No numerical solver is used for acceptance.

## One set of fourth-degree products in all positions

Write $t_{ij}=x_i\cdot x_j$, including $t_{ii}=1$. Average a fixed realization over the verified group of graph automorphisms, with the flags relabelled simultaneously. For every unordered pair of unordered pairs take the moment

$$
 C_{ij,kl}=\mathbb E[t_{ij}t_{kl}].
$$

A diagonal pair reduces this to an ordinary first moment. A repeated pair uses its second moment. When three distinct labels occur, use a moment in the [labelled triple comparison](../next/hybrid/README.md), applying the same verified permutation to the three labels. In particular these moments are linked even for triples containing no mesh edge. For four distinct labels keep a single new variable on the orbit of the unordered pair of pairs. Its absolute value is at most one.

On an [adjacent pair of triangles](../geometry/README.md), let $t_e=m_e+r_e z_e$ be the full interval normalization, for $z_e$ between $-1$ and $1$. For disjoint pairs $e,f$ on these four labels, use

$$
 \mathbb E[z_e z_f] = \frac{C_{e,f}-m_e\mathbb E[t_f]-m_f\mathbb E[t_e]+m_e m_f}{r_e r_f}
$$

in the unconditional moments. The partial moments with the indicator of an insertion stay separate. This shares the same variables across the whole mesh while retaining all existing conditional tests. For an edge known strong, the ordinary four-point tests are the strong-state tests with the entire measure in that state.

## Three simultaneous Gram tests

Consider the following collections of real vectors or matrices. In the first collection include a scalar constant indexed by the empty tuple.

| Collection | Index | Entry |
|---|---|---|
| Scalar | $\varnothing$, $i<j$ | $1$, $t_{ij}$ |
| Alternating | $i<j$ | $x_i\times x_j$ |
| Symmetric traceless | $i\le j$ | $(x_i x_j^T+x_j x_i^T)/2-t_{ij}I/3$ |

Their expected Gram matrices are positive semidefinite. The scalar matrix uses $C$ directly. By the cross product identity and the Frobenius inner product, the other two matrices have entries respectively

$$
 C_{ik,jl}-C_{il,jk},
 \qquad \frac12(C_{ik,jl}+C_{il,jk})-\frac13 C_{ij,kl}.
$$

The dimension three enters explicitly in the trace correction. In total the three Gram matrices before symmetry reduction have orders 232, 231 and 253.

## Reduction by real characters

Let $G$ be the finite group of relabellings. Write $w_e$ for one collection above, interpreting a reversed pair by a minus sign only in the alternating collection. Use each homomorphism $\chi:G\to\{1,-1\}$ verified by direct multiplication. Define

$$
 u_e=|G|^{-1}\sum_{g\in G}\chi(g)w_{ge}.
$$

For every index pair, the invariance of the averaged distribution gives

$$
 \mathbb E\langle u_e,u_f\rangle
 = |G|^{-1}\sum_{h\in G}\chi(h)\mathbb E\langle w_e,w_{hf}\rangle .
$$

Indeed, expand the double sum and relabel by the inverse of the first permutation. The remaining permutation $h$ occurs $|G|$ times and the character product is $\chi(h)$. Thus each displayed block is an expected Gram matrix. We keep one representative of each index orbit and drop any vector with identically zero coefficients after collecting signed images. Omitting rows and columns is permitted. No completeness theorem for representations is needed. Row 12279 has four such characters and hence twelve blocks.

For each block, subtract the contraction with a supplied dyadic positive factor times its transpose from the inherited energy comparison. The checker verifies the signs and label transfers, rebuilds every coefficient over the rationals, and subtracts the absolute value of every residual coefficient of a nonconstant variable. The resulting rational bound can be rounded down safely.

