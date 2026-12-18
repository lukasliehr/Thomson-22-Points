# The Thomson problem for 22 points

> This repository is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**, led by Henry Cohn, Javier Gómez-Serrano, Liudmyla Kryvonos, Lukas Liehr, and Mitchell A. Taylor. The project homepage [lean-geometry.com](https://lean-geometry.com) provides links to various other repositories associated with the project.

This repository contains a Lean 4 formalization of the solution of the Thomson problem for
$N=22$ points on the sphere $S^2$. The main theorem says that the Coulomb energy has a minimizer,
that the minimizer is unique up to orthogonal transformations and relabelling of the points, that
it consists of the six vertices of a regular octahedron, of the four vertices of a regular
tetrahedron and of the twelve images of one further point under the symmetries of the tetrahedron,
that its symmetry group is the full symmetry group $T_d$ of the tetrahedron, that its convex hull
is a polyhedron with 60 edges and 40 triangular faces, and where it lies: the minimizer is
determined by one number, which is given up to $10^{-104}$, and the minimal energy is given up to
$10^{-100}$.

Two parts of the theorem describe the shape of the minimizer. The first is its symmetry group
$T_d$, which consists of 24 orthogonal transformations. Twelve of them are rotations: the
identity, the rotations by $\pi$ about the three axes through opposite vertices of the octahedron,
and the rotations by $2\pi/3$ and $4\pi/3$ about the four axes through the vertices of the
tetrahedron. The other twelve are the reflections in the six planes through two vertices of the
tetrahedron and the centre, and the rotations by $\pi/2$ and $3\pi/2$ about the three axes of the
octahedron, each followed by the reflection in the plane perpendicular to its axis. These 24 map
the minimizer onto itself, and no other orthogonal transformation does. In particular the
minimizer is its own mirror image. The points are three orbits of the group: the six vertices of
the octahedron, the four vertices of the tetrahedron, and the other twelve points, of which two
lie in each of the six mirror planes. The second part is the polyhedron: the points are the
vertices of a convex polyhedron with 60 edges and 40 faces, all of which are triangles, and the
theorem lists the edges and the faces. Of the faces, 24 have one corner of each of the three
kinds, twelve have a vertex of the octahedron and two of the twelve points as corners, and four
have three of the twelve points as corners. The vertices of the octahedron and of the tetrahedron
have six neighbours and the other twelve points have five.

![The minimizer for 22 points on the unit sphere, rotating about an axis through a vertex of the tetrahedron.](Visualization/thomson-22-minimizer.svg)

## Preliminaries

For a configuration $Y=(y_0,\ldots,y_{21})$ of distinct points on $S^2$ let

```math
E(Y)=\sum_{0\le i\lt j\le 21}\frac{1}{\lVert y_i-y_j\rVert}.
```

For a real number $s$ let

```math
u=\frac{1}{\sqrt{2+s^2}},\qquad v=\frac{1}{\sqrt3},\qquad w=s\,u,
```

and let $X(s)=(x_0,\ldots,x_{21})$ be the following 22 points of $\mathbb{R}^3$: row $i$ of the
table contains the three coordinates of the point $x_i$, and the rows are numbered from $0$ to
$21$.

```math
X(s)=\left(\begin{array}{rrr}
1 & 0 & 0\\
-u & w & u\\
u & -u & w\\
-1 & 0 & 0\\
-u & -w & -u\\
v & -v & -v\\
0 & 1 & 0\\
0 & 0 & -1\\
-v & v & -v\\
w & u & -u\\
w & -u & u\\
0 & -1 & 0\\
u & -w & u\\
v & v & v\\
-u & u & w\\
u & w & -u\\
-u & -u & -w\\
0 & 0 & 1\\
-w & -u & -u\\
u & u & -w\\
-v & -v & v\\
-w & u & u
\end{array}\right)
```

All points lie on $S^2$, because $2u^2+w^2=1$. The six points $x_0,x_3,x_6,x_7,x_{11},x_{17}$ are
the vertices of a regular octahedron, and the four points $x_5,x_8,x_{13},x_{20}$ are the vertices
of a regular tetrahedron. The other twelve points arise from the point $x_{19}=(u,u,-w)$ by the
permutations of the coordinates and by changes of the signs of two coordinates. These maps are the
symmetries of the tetrahedron: for a permutation $\sigma$ of $\lbrace 0,1,2\rbrace$ and a vector
of signs $\varepsilon=(\varepsilon_0,\varepsilon_1,\varepsilon_2)$ among $(1,1,1)$, $(1,-1,-1)$,
$(-1,1,-1)$, $(-1,-1,1)$ let

```math
S_{\sigma,\varepsilon}(p_0,p_1,p_2)=
(\varepsilon_0\,p_{\sigma(0)},\ \varepsilon_1\,p_{\sigma(1)},\ \varepsilon_2\,p_{\sigma(2)}).
```

There are six permutations and four vectors of signs, so these are 24 maps. Let

```math
\begin{aligned}
s_0&=0.19970166517668889656583961676107747066314733193793\\
&\qquad\,\,13495575219858658286974374072154700202375180887976\\
&\qquad\,\,2531,\\
E_0&=185.28753614930758204399720698044504943601705813869173\\
&\qquad\,\,\,\,\,\,\,87900206671648622005129454133833821554599740780225.
\end{aligned}
```

The lines of digits of $s_0$ are one number with 104 decimal places, and those of $E_0$ are one
number with 100 decimal places.

## Formalized theorem

**Theorem.** There exists a real number $s$ with $s_0\lt s\lt s_0+10^{-104}$ such that the
configuration $X=X(s)$ has the following properties:

1. The number $s$ is the only critical parameter: it is the only number $t$ with
   $0.1996\le t\le 0.1998$ at which the derivative of the function $t\mapsto E(X(t))$ vanishes.
2. $X$ consists of 22 distinct points of $S^2$. Every configuration $Y$ of 22 distinct points on
   $S^2$ satisfies $E(Y)\ge E(X)$, with equality if and only if $Y$ arises from $X$ by an
   orthogonal transformation and a relabelling of the points.
3. The symmetry group of $X$ is the symmetry group $T_d$ of the regular tetrahedron: the 24 maps
   $S_{\sigma,\varepsilon}$ map the set $\lbrace x_0,\ldots,x_{21}\rbrace$ onto itself, and they
   are the only orthogonal transformations of $\mathbb{R}^3$ with this property.
4. The convex hull of $X$ is a polyhedron with 22 vertices, 60 edges and 40 triangular faces. Its
   faces are the triangles with the corners $x_i,x_j,x_k$ for the 40 triples $(i,j,k)$ below, and
   its edges are the 60 sides of these triangles. Precisely: if a plane has all points of $X$ on
   one side and contains at least one of them, then the points of $X$ in the plane are a single
   point, or the two endpoints of an edge, or the three corners of a face; and every point, every
   edge and every face arises from such a plane.
5. The minimal energy satisfies $E_0\lt E(X)\lt E_0+10^{-100}$.

The 40 triples of the faces are

```math
\begin{gathered}
(0,2,5),\ (0,2,12),\ (0,5,15),\ (0,12,13),\ (0,13,19),\ (0,15,19),\ (1,3,14),\ (1,3,20),\\
(1,14,21),\ (1,17,20),\ (1,17,21),\ (2,5,11),\ (2,10,11),\ (2,10,12),\ (3,4,8),\ (3,4,16),\\
(3,8,14),\ (3,16,20),\ (4,7,8),\ (4,7,18),\ (4,16,18),\ (5,7,15),\ (5,7,18),\ (5,11,18),\\
(6,8,9),\ (6,8,14),\ (6,9,19),\ (6,13,19),\ (6,13,21),\ (6,14,21),\ (7,8,9),\ (7,9,15),\\
(9,15,19),\ (10,11,20),\ (10,12,17),\ (10,17,20),\ (11,16,18),\ (11,16,20),\ (12,13,17),\ (13,17,21).
\end{gathered}
```

The first property determines $s$, and the bounds for $s$ say that the digits of $s_0$ are the
first 104 decimal places of $s$. By the second property every minimizer arises from $X$ by an
orthogonal transformation $U$ and a relabelling. So its symmetry group consists of the 24
transformations $USU^{-1}$, where $S$ runs through the symmetry group of $X$, and its convex hull
is a polyhedron with the same edges and faces after the relabelling. By the fifth property the
digits of $E_0$ are the first 100 decimal places of the minimal energy.

`thomson_22_points` is the Lean formulation of this theorem. The following declaration is from
[Showcase.lean](Showcase.lean), which contains all definitions that the statement uses and imports
only Mathlib.

```lean
theorem thomson_22_points :
    ∃ s : ℝ,
      s₀ < s ∧ s < s₀ + 1 / 10 ^ 104 ∧
      (∀ t, IsCriticalParameter t ↔ t = s) ∧
      IsUniqueMinimizer (X s) ∧
      HasSymmetryGroupTd (X s) ∧
      IsPolyhedron (X s) ∧
      E₀ < E (X s) ∧ E (X s) < E₀ + 1 / 10 ^ 100
```

The configuration and the first property are the following definitions of the same file. Here
`!₂[x, y, z]` is the vector with the coordinates $(x,y,z)$, and `HasDerivAt f 0 s` says that the
function `f` has the derivative $0$ at `s`.

```lean
def X (s : ℝ) : Fin 22 → Point :=
  let u : ℝ := 1 / √(2 + s ^ 2)
  let v : ℝ := 1 / √3
  let w : ℝ := s * u
  ![!₂[ 1,  0,  0], !₂[-u,  w,  u], !₂[ u, -u,  w], !₂[-1,  0,  0],
    !₂[-u, -w, -u], !₂[ v, -v, -v], !₂[ 0,  1,  0], !₂[ 0,  0, -1],
    !₂[-v,  v, -v], !₂[ w,  u, -u], !₂[ w, -u,  u], !₂[ 0, -1,  0],
    !₂[ u, -w,  u], !₂[ v,  v,  v], !₂[-u,  u,  w], !₂[ u,  w, -u],
    !₂[-u, -u, -w], !₂[ 0,  0,  1], !₂[-w, -u, -u], !₂[ u,  u, -w],
    !₂[-v, -v,  v], !₂[-w,  u,  u]]

def IsCriticalParameter (s : ℝ) : Prop :=
  0.1996 ≤ s ∧ s ≤ 0.1998 ∧ HasDerivAt (fun t => E (X t)) 0 s
```

The third and the fourth property are the following definitions. In the first two `signs` is the
list of the four vectors of signs, `symmetry σ k` is the map $S_{\sigma,\varepsilon}$ for the
vector $\varepsilon$ = `signs k` of this list, and `IsSymmetry f Z` says that `f` maps the set of
the points of `Z` onto itself. In the other two `edges` and `triangles` are the lists of the 60
pairs and of the 40 triples, and `inner ℝ u p` is the inner product. The points are numbered from
0 to 21 and the coordinates from 0 to 2, as above.

```lean
def symmetry (σ : Equiv.Perm (Fin 3)) (k : Fin 4) (p : Point) : Point :=
  !₂[signs k 0 * p (σ 0), signs k 1 * p (σ 1), signs k 2 * p (σ 2)]

def HasSymmetryGroupTd (Z : Fin 22 → Point) : Prop :=
  (∀ σ k, IsSymmetry (symmetry σ k) Z) ∧
    ∀ U : Point ≃ₗᵢ[ℝ] Point, IsSymmetry U Z → ∃ σ k, ⇑U = symmetry σ k

def IsFace (Z : Fin 22 → Point) (S : Set (Fin 22)) : Prop :=
  S.Nonempty ∧ ∃ (u : Point) (c : ℝ), u ≠ 0 ∧
    ∀ i, inner ℝ u (Z i) ≤ c ∧ (inner ℝ u (Z i) = c ↔ i ∈ S)

def IsPolyhedron (Z : Fin 22 → Point) : Prop :=
  ∀ S : Set (Fin 22), IsFace Z S ↔
    (∃ i, S = {i}) ∨ (∃ i j, (i, j) ∈ edges ∧ S = {i, j}) ∨
      (∃ i j k, (i, j, k) ∈ triangles ∧ S = {i, j, k})
```

<table><tr><td>

**Dependencies:** The proof of `thomson_22_points` in
[Showcase_WithProofs.lean](Showcase_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`, Lean's three standard axioms. It uses neither
`native_decide` nor `sorry`.

</td></tr></table>

## Lean entry points

- [Showcase.lean](Showcase.lean): the definitions and the statement of the theorem, with `sorry`
  in place of the proof. Mathlib is its only import.
- [Showcase_WithProofs.lean](Showcase_WithProofs.lean): the same definitions and the same
  statement with the complete proof, followed by a test of its axioms. The proof takes the number
  $s$ from `T22.candidate` and the statements of the certificates from `T22.Census.verified`. The
  lemmas before it translate the definitions of the statement into those of the library `T22`:
  `X_eq` and `E_eq` for the configuration and the energy, `hasSymmetryGroupTd` for the symmetry
  group and `isPolyhedron` for the polyhedron.
- [LeanCode/T22/Basic.lean](LeanCode/T22/Basic.lean) and
  [LeanCode/T22/Candidate.lean](LeanCode/T22/Candidate.lean): the definitions of the library and
  the part of the theorem that concerns the configuration $X(s)$ alone. The structure
  `T22.Candidate s` says that $s$ is the only critical parameter, that $s$ and the energy of
  $X(s)$ have the decimal places of the theorem, that $X(s)$ is a configuration in equilibrium,
  that it has 24 symmetries, and that its convex hull has 60 edges, 40 triangular faces and no
  face with more than three points; `T22.candidate` proves that such a number $s$ exists.
  `T22.optimal_of_minimizers` derives the second property of the theorem from the statement that
  every global minimizer is congruent to $X(s)$.
- [LeanCode/T22/Evidence.lean](LeanCode/T22/Evidence.lean),
  [LeanCode/T22/Analytic.lean](LeanCode/T22/Analytic.lean) and
  [LeanCode/T22/Classify.lean](LeanCode/T22/Classify.lean): the last step of the proof. The
  structure `T22.Census.Certificates` consists of the sixteen statements that the argument takes
  from the certificates. `T22.Census.Certificates.classify` derives from them that every global
  minimizer is congruent to $X(s)$, `T22.Census.Certificates.optimal` derives the second property
  of the theorem, and `T22.Census.verified` proves the sixteen statements.
- [LeanCode/T22/Formula.lean](LeanCode/T22/Formula.lean) and
  [LeanCode/T22/Param.lean](LeanCode/T22/Param.lean): the energy of $X(s)$ as a function of $s$
  (`T22.energy_formula`), and the critical parameter with its 104 decimal places, its uniqueness
  and the 100 decimal places of the energy (`T22.parameter`).
- [LeanCode/T22/Minimizer.lean](LeanCode/T22/Minimizer.lean) and
  [LeanCode/T22/Stationary.lean](LeanCode/T22/Stationary.lean): existence of a minimizer
  (`T22.exists_minimizer`) and the equations of equilibrium at a minimizer
  (`T22.stationary_of_minimizes`).
- [LeanCode/T22/ReferenceCase.lean](LeanCode/T22/ReferenceCase.lean): uniqueness for the contact
  graph of the candidate. A minimizer whose contact graph is that of $X(s)$ is congruent to
  $X(s)$ (`T22.Census.reference_case`).
- [LeanCode/T22/Symmetry.lean](LeanCode/T22/Symmetry.lean): the symmetry group. The 24 maps are
  the transformations `T22.Sym.realize s u`; they are distinct (`T22.Sym.realize_inj`), and every
  orthogonal transformation that maps the configuration onto itself is one of them
  (`T22.Sym.realize_surj`).
- [LeanCode/T22/Faces.lean](LeanCode/T22/Faces.lean): the polyhedron. The sets of two and of three
  points that a supporting plane cuts out are the 60 pairs and the 40 triples
  (`T22.Face.candidate_pair_faces`, `T22.Face.candidate_tri_faces`), and no supporting plane
  contains more than three points (`T22.face_counts`). These modules and the module of the
  symmetry group depend on no data module of [Certificates](Certificates).
- [comparator.json](comparator.json): Comparator configuration for the theorem and its
  definitions in the two showcase files.

## Repository layout

| Path | Contents |
| --- | --- |
| [Showcase.lean](Showcase.lean) | The statement of the main theorem, self-contained on the basis of Mathlib. |
| [Showcase_WithProofs.lean](Showcase_WithProofs.lean) | The same statement with its proof. |
| [AnalyticArguments](AnalyticArguments) | The proof in the form that Lean verifies (TeX and PDF): the theorem, the strategy, the statements that Lean takes from the certificates, and the arguments that lead from them to the theorem, with the names of their Lean theorems. |
| [LeanCode](LeanCode) | The Lean code of the verification: checkers and their soundness theorems (`CAP`), the reader of hexadecimal numerals (`CAPNumeral`), and the proof for 22 points (`T22`): 3,314 modules with definitions, soundness theorems, analytic arguments and small certificates. |
| [Certificates](Certificates) | The data of the certificates: 4,844 further modules of the library `T22`, stored compressed (0.6 GB), the list of the SHA-256 of all modules, and the program that unpacks them into `LeanCode/T22`. |
| [Visualization](Visualization) | The animation above, an SVG file of 130 kB, and the program that writes it. |
| [lakefile.toml](lakefile.toml), [lake-manifest.json](lake-manifest.json), [lean-toolchain](lean-toolchain) | The Lake project. They pin Lean 4.33.0 and the revision of Mathlib. |

## Building

The project uses Lean 4.33.0. The dependencies are pinned in
[lake-manifest.json](lake-manifest.json). To unpack the certificates and to compile both showcase
files with everything that they import, run

```sh
python3 Certificates/unpack.py
lake exe cache get
LEAN_NUM_THREADS=4 lake build
```

`Showcase.lean` produces one expected `sorry` warning. Many modules of `T22` end with the command
`#print axioms`; the build prints their messages, which name only the three standard axioms.
`Certificates/unpack.py` writes the 4,844 data modules into `LeanCode/T22` and compares all 8,232
modules of the three libraries with the SHA-256 values of
[Certificates/MANIFEST.sha256](Certificates/MANIFEST.sha256); it needs Python 3 only. The unpacked
modules need 2.7 GB of disk space.

`lake build` compiles the 8,232 modules of the three libraries and the two showcase files on top
of Mathlib. `LEAN_NUM_THREADS` is the number of modules compiled at a time. The memory decides how
many these can be: a module needs the more memory the larger the part of the proof is that it
imports, and the last modules need about 10 GB each; among them is `Showcase_WithProofs`, which
loads the proofs of all certificates. The `.lake` directory of a complete build needs about 35 GB
of disk space: 11 GB for the compiled modules of this repository, 8 GB for Mathlib and the other
packages, and an estimated 17 GB for the setup files that Lake writes, one of about 2 MB for each
module.

The proof was compiled in stages while it was developed, and every module of the three libraries
is byte for byte the module of that verified build, as the manifest records; the two showcase
files were compiled with Lake on top of that build. The time and the peak memory of one
uninterrupted build of this repository have not been measured; the numbers above are from the
build in stages.

## The reference proof

An earlier computer-assisted proof of the theorem, with programs that verify its own certificates
and do not use Lean, preceded the formalization. The Lean proof follows its mathematical strategy
and does not use any of its programs or results: every number that enters the Lean proof is
checked by the Lean kernel. The last section of
[AnalyticArguments/analytic_arguments.pdf](AnalyticArguments/analytic_arguments.pdf) lists the
points at which the two proofs differ.
