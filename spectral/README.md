# A single stationary inequality on completed triangulations

This is a conditional exclusion test for 22 points. One certificate covers all allowed choices of weak diagonals within a completed graph. The labels of its vertices are arbitrary. No optimization software is needed to verify the certificate.

## Replay

From this directory, with C++20, LAPACK, BLAS and Python with python-flint, run

```sh
bash replay.sh
```

The script uses the existing rational routines and integer Bernstein checker in `../refs/study/counts`. Set `STUDY` to the study package directory if it is elsewhere. The script constructs `finalxp.txt`, verifies its digest and builds `score10`. For any input list in the same graph6 format, use

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
./score10 finalxp.txt input.g6 unresolved.g6 24
```

Each record is an order-22 graph6 string followed by LF. The output preserves order. Every graph for which the integer comparison does not establish a strict exclusion is written to the output. LAPACK and the iteration count affect how many certificates are found. They have no role in accepting a certificate. See `../maps/pass.sh` for the larger run.

The same certificate supports a second pass with a different value of \(\eta\). Once the polynomial checker is compiled, the following command checks the witness once and generates three tables. Each integer after a filename is \(1/\eta\). The allowance of \(7\cdot10^{-7}\) is shared.

```sh
python verify.py finalxp.json finalxp.txt 250 .0000007 finalxp292.txt 292 finalxp322.txt 322
```

The [additional table log](retune.log) gives the support sizes and verified digests.

## Assumptions

Take a stationary tuple of distinct unit vectors in three dimensions, with Coulomb energy at most \(U=185.287536150\). Assume a labelled triangulation of its vertices with degrees from 4 through 10 and exactly two common neighbors of every edge. Every 3-cycle must be facial. Write \(t_{ij}=x_i\cdot x_j\). The required closed inequalities are

* All products on distinct vertices are at most \(b=.795\).
* Edges have product at least \(l=.334978\). Those touching a degree-four vertex have product at least \(a=.475\).
* Nonedges have product at most \(a\). With zero common neighbors they have product at most \(.115\).
* On each face, at least two of the three products are at least \(a\), and the three-by-three Gram matrix minus \(h^2\mathbf1\mathbf1^T\) is positive semidefinite for \(h=.817\).

These are inputs to this test. Their geometric and analytic justifications and the coverage of the graph list are separate steps. In particular, the program never infers geometric assumptions by inspecting the graph.

## Three-point reduction

The construction uses the rooted tangent kernels and stationarity identity in §§1 and 11 of the 18-point argument. It changes the product domains and keeps extra information from the degree-zero angular kernel. All decimals above are rationals.

Give pair \(ij\) a label \(e\) equal to one for any triangulation edge and zero otherwise. The two domains are \([-1,a]\) and \([l,b]\). They overlap, so the same product can have different labels on different pairs. Use the Chebyshev coordinate mapping each domain to \([-1,1]\). At a vertex \(i\), let \(B_e(t)\) be the Chebyshev vector in its designated slots for that label, zero elsewhere. The number of slots in each group depends on the angular order \(k\). Define

\[
 S_{ik}=\sum_{j\ne i}\zeta_i(j)^k B_{e_{ij}}(t_{ij}),\qquad
 R_{ik}=S_{ik}^*F_k S_{ik}.
\]

Here \(\zeta\) is the complex coordinate of the tangent projection in an orthonormal frame. Each \(F_k\) is supplied as a Gram factorization. The cross term for two endpoints at a root uses the real part of the corresponding angular product. Its recurrence starts at \(1,w-uv\), with \(u,v\) the products at the root and \(w\) the opposite product. The next term is twice \((w-uv)\) times the previous term minus \((1-u^2)(1-v^2)\) times its predecessor.

The basic triple slack is the sum of the following terms.

* Take the Coulomb potential on each pair divided by 20, and subtract the certificate constant \(C_0\) once per triple.
* Subtract \(2\sum_s z_s P_s(t)/20\) on each pair, with nonnegative \(z_s\) and the normalized Legendre polynomials.
* Subtract the off-diagonal terms of the rooted forms within the triple. Distribute their diagonal terms with a minus sign over the 20 triples containing each pair.
* Add the expansion of \(\sum_i G_i\cdot\sum_{j\ne i} f_{e_{ij}}(t_{ij})x_j\), with \(G_i\) the zero tangent force and \(f_e\) the polynomial in the certificate's `st` field. Again divide each two-label term by 20. The coefficient on the potential after the diagonal force addition is \(1+(1+t)f_e(t)\).
* Add a free share \(H_{e,r}(t)\) on each pair, with \(r\) the number of edges among the other two pairs.

There is one polynomial test per edge count \(j=0,1,2,3\). The code uses the checked radial approximations in `counts/ref/check_faces.py` and the assembly in `counts/verify.py`. For the last test put the possibly weak edge first. By symmetry this covers any assignment of the weak edge. Restrict the two other variables to \([a,b]\), and use the determinant after subtracting \(h^2\mathbf1\mathbf1^T\) as the nonnegative constraint. For the other three tests use the ordinary Gram determinant. Degree-24 Bernstein coefficients and integer subdivision give a loss \(\epsilon_j\) per triple of type \(j\), including the explicitly added allowance.

For a pair whose endpoint degrees sum to \(d\) and whose common-neighbor count is \(c\), the numbers of third vertices of each type are

\[
 (m_0,m_1,m_2)=(20-d+2e+c,\ d-2e-2c,\ c).
\]

Summing the tested inequalities and dropping the nonnegative scalar-weight Legendre sums gives

\[
 E-U\ge B+\sum_{i<j}p^{(0)}_{ij}(t_{ij})+\sum_{i,k}R_{ik},
 \quad B=1540 C_0-22\sum_s z_s-U,
\]
\[
 p^{(0)}_{ij}(t)=-\sum_{r=0}^2 m_r
 \left(H_{e,r}(t)+\epsilon_{e+r}/3\right).
\]

Charging one third of the actual loss to each of a triple's pairs avoids multiplying the worst loss by all 1,540 triples.

## Extra degree information

Assign each vertex the index \(D_i=\min(d_i,7)-4\), where \(d_i\) is its degree in the completed triangulation. The actual degrees still enter all three multiplicities above. The indices group degrees 7 through 10 only for the additional matrices.

Let the positive matrix in `augmented` have leading block \(F_0\), adjoining columns \(Y_D\) and bottom block \(L\). On the augmented vector consisting of \(S_{i0}\) and the unit vector at index \(D_i\), it yields

\[
 R_{i0}\ge -2Y_{D_i}^{T}S_{i0}-L_{D_i D_i}.
\]

Also let \(M_s\) be the positive matrices in `degree_psd`. The pullback along \(i\mapsto D_i\) is positive semidefinite. Its trace product with the order-\(s\) Legendre matrix is nonnegative. Subtract these products from the bound and drop the other rooted squares. The resulting pair polynomial is

\[
\begin{aligned}
 p_v(t)={}&p^{(0)}_{ij}(t)-2(Y_I+Y_J)^TB_e(t)
   -(L_{II}+L_{JJ})/21 \\
 &-\sum_s\big[2(M_s)_{IJ}P_s(t)
           +((M_s)_{II}+(M_s)_{JJ})/21\big],
 \qquad I=D_i,\;J=D_j.
\end{aligned}
\]

The divisor 21 distributes every diagonal contribution over all pairs incident to that vertex. The type \(v\) records \(e,c\) and the two sorted actual degrees. Matrix positivity uses exact dyadic Gram factors throughout. The verifier checks the principal block equality before using the enlarged matrix.

## One rank-three comparison

Put \(\eta=1/250\). The admissible pair interval uses the stated hypotheses and, when \(c>0\), the bound

\[
 t\ge\frac{2c l^2}{1+(c-1)b}-1 .
\]

Indeed \((x_i+x_j)\cdot\sum x_k\ge 2cl\) over the common neighbors and \(\|\sum x_k\|^2\le c(1+(c-1)b)\). Use Cauchy–Schwarz. This applies to the completed graph because every added diagonal has product at least \(l\).

For each pair type, let \(m_v(x)\) be a lower bound for the minimum of \(p_v(t)/\eta-t^2+2xt\) over its interval. For any real symmetric matrix \(X\), real shift \(s\), and Gram matrix \(G\) of the tuple, direct summation gives

\[
\begin{aligned}
 (E-U)/\eta\ge{}& B/\eta+\sum_{i<j}m_{v_{ij}}(X_{ij})+
   \operatorname{tr}X -11+22s\\
   &+\tfrac12\|G\|_F^2-\langle X+sI,G\rangle.
\end{aligned}
\]

The second line is at least \(-\tfrac12\sum_{j=1}^3\max(0,\lambda_j(X+sI))^2\), with eigenvalues in descending order. This follows by the trace inequality and minimizing the three scalar quadratics. The Gram matrix is positive semidefinite and has rank at most three.

The two checkers adapt the arithmetic in §§11–12 and `Certificates/N18/innerwork` of the 18-point proof.

1. `verify.py` rounds the interval outwards to cells of width \(2^{-10}\). In each cell it rounds Bernstein coefficients of the polynomial without \(2xt\) downward in units of \(2^{-38}\). The line through the endpoint coefficients is lowered until its Bernstein coefficients all lie below these rounded values. The lesser endpoint at each shared node preserves both inequalities. The lower convex hull of the nodes gives the same minimum after adding a linear function as minimizing over all nodes. The generated support table has 81,801 vertices.
2. `spectral.cpp` uses numerical diagonalization to propose \(X,s\) and a matrix \(V\) of approximate eigenvectors as rows. The integer check rounds all three to units of \(2^{-24}\), checks symmetry and recomputes all support minima. It forms \(M=VV^T\), \(D=V(X+sI)V^T\), \(u_i=D_{ii}+\sum_{j\ne i}|D_{ij}|\) and \(r=\min_i(M_{ii}-\sum_{j\ne i}|M_{ij}|)\). It requires \(r\ge1/2\). Since \(M\succeq rI\) and \(D\preceq\operatorname{diag}(u_i)\), the min-max principle after the invertible substitution \(V^T\) bounds the three positive parts by the three largest \(\max(0,u_i)/r\). The scaled ceilings are used in the subtraction. Only a strictly positive result discards the graph.

For the integer checks, \(|X_{ij}|,|s|\le64\), \(|V_{ij}|\le2\). Scaled entries of \(V(X+sI)\) are bounded by \(23\cdot 2^{55}\), row sums for \(M\) by \(22^2 2^{50}\), both within signed 64 bits. Row sums for \(D\) are bounded by \(22^2\cdot23\cdot 2^{80}\), within signed 128 bits. The eigenvalue ceilings are checked below or equal to \(2^{50}\). Signed 128 bits suffice for their squares and all accumulated terms in units of \(2^{-49}\). The support ordinates have magnitude at most \(2^{52}\) and each added affine term at most \(2^{45}\) in units of \(2^{-38}\).

## Checked runs

The [replay log](replay.log) records the first three inputs and surviving lists by SHA-256. The script processes each of these when present. The last row uses the same witness and checker on all eight enumerated batches via [pass.sh](../maps/pass.sh).

| Input | Records | Excluded | Unresolved |
|---|---:|---:|---:|
| `tri22.g6` | 1,735 | 571 | 1,164 |
| `sample7.g6` | 17,706 | 16,121 | 1,585 |
| `pilot.g6` | 62,500 | 62,389 | 111 |
| Full enumeration | 62,083,314 | 61,968,551 | 114,763 |

The three test lists have different sampling rules and may overlap. The pilot was drawn from the full enumeration. The last row gives the result of the first pass only. The unresolved graph6 stream has SHA-256 digest `96f42e0b328a24c89afce2cbd40417b38542291de21ae75e61fc9a03117e60bf`. Exclusion transfers through relabelling because the assumptions and energy are invariant under simultaneous permutation.

The [optional proposal code](proposal/README.md) is separate from replay.
