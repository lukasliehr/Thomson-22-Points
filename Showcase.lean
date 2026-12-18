import Mathlib

/-!
# The Thomson problem for 22 points

The Thomson problem asks for the configurations of `N` points on the unit sphere of `ℝ³` that
minimize the Coulomb energy, the sum of the reciprocal distances over all pairs of points.
This file states its solution for `N = 22`: the minimizer consists of the six vertices of a
regular octahedron, of the four vertices of a regular tetrahedron and of the twelve images of one
further point under the symmetries of the tetrahedron; it is unique up to orthogonal
transformations and relabelling of the points, its symmetry group is the full symmetry group `T_d`
of the tetrahedron, which has 24 elements, and its convex hull is a polyhedron with 60 edges and
40 triangular faces.

All definitions needed to read the statement are included here, and Mathlib is the only import.
The same statement, with its proof, appears in `Showcase_WithProofs.lean`.
-/

noncomputable section

namespace Thomson22

/-! ## Configurations and Coulomb energy -/

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Twenty-two distinct points on the unit sphere. -/
def IsConfiguration (Y : Fin 22 → Point) : Prop :=
  (∀ i, ‖Y i‖ = 1) ∧ Function.Injective Y

/-- The Coulomb energy, summed over the 231 unordered pairs of points.
(For two equal points Lean evaluates `1 / 0` to `0`; the theorem below concerns configurations
of distinct points only.) -/
def E (Y : Fin 22 → Point) : ℝ :=
  ∑ i : Fin 22, ∑ j : Fin 22 with i < j, 1 / ‖Y i - Y j‖

/-- `Y` arises from `Z` by an orthogonal transformation and a permutation of the labels.
Here `Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ³` onto itself, that is, of
the orthogonal transformations, and `Equiv.Perm (Fin 22)` is the type of the permutations of the
labels `0, …, 21`. -/
def Congruent (Y Z : Fin 22 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 22)),
    ∀ i, Y i = U (Z (σ i))

/-- `Z` is a configuration that attains the global minimum of the energy, and equality occurs
exactly at its congruent copies. -/
def IsUniqueMinimizer (Z : Fin 22 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    E Z ≤ E Y ∧ (E Y = E Z ↔ Congruent Y Z)

/-! ## An octahedron, a tetrahedron and an orbit of twelve points -/

/-- `X(s)` consists of the following 22 points, where `u = 1/√(2 + s²)`, `v = 1/√3` and
`w = s·u`.

* The six points `(±1, 0, 0)`, `(0, ±1, 0)`, `(0, 0, ±1)`, which are the vertices of a regular
  octahedron. They have the labels `0, 3, 6, 7, 11, 17`.
* The four points `(±v, ±v, ±v)` with an even number of minus signs, which are the vertices of a
  regular tetrahedron. They have the labels `5, 8, 13, 20`.
* The twelve points that arise from `(u, u, -w)` by the permutations of the coordinates and by
  changes of the signs of two coordinates. These are the images of the point
  `(1, 1, -s)/√(2 + s²)` under the 24 symmetries of the tetrahedron; each of them is the image
  under two symmetries.

Here `!₂[x, y, z]` is the Euclidean vector with coordinates `(x, y, z)`, and `![x₀, …, x₂₁]` is
the family with the entries `x₀, …, x₂₁`. -/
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

/-- `s` is a critical parameter: it lies between `0.1996` and `0.1998`, and the energy `E(X(t))`,
as a function of the parameter `t`, has the derivative `0` at `t = s`. -/
def IsCriticalParameter (s : ℝ) : Prop :=
  0.1996 ≤ s ∧ s ≤ 0.1998 ∧ HasDerivAt (fun t => E (X t)) 0 s

/-! ## The symmetry group -/

/-- The four changes of signs with an even number of minus signs. -/
def signs : Fin 4 → Fin 3 → ℝ :=
  ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

/-- The 24 symmetries of the regular tetrahedron with the vertices `(±1, ±1, ±1)/√3` with an even
number of minus signs: the map `symmetry σ k` permutes the coordinates of a point by the
permutation `σ` of `0, 1, 2` and then changes their signs by `signs k`. It maps `(p₀, p₁, p₂)` to
`(± p_σ(0), ± p_σ(1), ± p_σ(2))`. For the identity `σ` and `k = 0` it is the identity. The twelve
maps with an even permutation `σ` are the rotations of the tetrahedron. The twelve maps with an
odd permutation `σ`, that is, with a transposition of two coordinates, are not rotations: six of
them are reflections in planes, and the other six are rotations by `π/2` or `3π/2` about a
coordinate axis, each followed by the reflection in the plane perpendicular to this axis. Here
`Equiv.Perm (Fin 3)` is the type of the six permutations of `0, 1, 2`. -/
def symmetry (σ : Equiv.Perm (Fin 3)) (k : Fin 4) (p : Point) : Point :=
  !₂[signs k 0 * p (σ 0), signs k 1 * p (σ 1), signs k 2 * p (σ 2)]

/-- The map `f` of `ℝ³` is a symmetry of the configuration `Z`: it maps the set of the points of
`Z` onto itself. Here `Set.range Z` is the set `{Z 0, …, Z 21}` of the points of `Z`, and
`f '' S` is the image of the set `S` under `f`. -/
def IsSymmetry (f : Point → Point) (Z : Fin 22 → Point) : Prop :=
  f '' Set.range Z = Set.range Z

/-- The symmetry group of `Z` is the full symmetry group `T_d` of the tetrahedron: the 24 maps
`symmetry σ k` are symmetries of `Z`, and every orthogonal transformation that is a symmetry of
`Z` is one of them. Here `⇑U` is the orthogonal transformation `U` as a map of `ℝ³`. -/
def HasSymmetryGroupTd (Z : Fin 22 → Point) : Prop :=
  (∀ σ k, IsSymmetry (symmetry σ k) Z) ∧
    ∀ U : Point ≃ₗᵢ[ℝ] Point, IsSymmetry U Z → ∃ σ k, ⇑U = symmetry σ k

/-! ## The polyhedron -/

/-- The 60 edges of the polyhedron, as pairs of labels. -/
def edges : List (Fin 22 × Fin 22) :=
  [(0, 2), (0, 5), (0, 12), (0, 13), (0, 15), (0, 19), (1, 3), (1, 14), (1, 17), (1, 20),
   (1, 21), (2, 5), (2, 10), (2, 11), (2, 12), (3, 4), (3, 8), (3, 14), (3, 16), (3, 20),
   (4, 7), (4, 8), (4, 16), (4, 18), (5, 7), (5, 11), (5, 15), (5, 18), (6, 8), (6, 9),
   (6, 13), (6, 14), (6, 19), (6, 21), (7, 8), (7, 9), (7, 15), (7, 18), (8, 9), (8, 14),
   (9, 15), (9, 19), (10, 11), (10, 12), (10, 17), (10, 20), (11, 16), (11, 18), (11, 20),
   (12, 13), (12, 17), (13, 17), (13, 19), (13, 21), (14, 21), (15, 19), (16, 18), (16, 20),
   (17, 20), (17, 21)]

/-- The 40 triangular faces of the polyhedron, as triples of labels. -/
def triangles : List (Fin 22 × Fin 22 × Fin 22) :=
  [(0, 2, 5), (0, 2, 12), (0, 5, 15), (0, 12, 13), (0, 13, 19), (0, 15, 19), (1, 3, 14),
   (1, 3, 20), (1, 14, 21), (1, 17, 20), (1, 17, 21), (2, 5, 11), (2, 10, 11), (2, 10, 12),
   (3, 4, 8), (3, 4, 16), (3, 8, 14), (3, 16, 20), (4, 7, 8), (4, 7, 18), (4, 16, 18),
   (5, 7, 15), (5, 7, 18), (5, 11, 18), (6, 8, 9), (6, 8, 14), (6, 9, 19), (6, 13, 19),
   (6, 13, 21), (6, 14, 21), (7, 8, 9), (7, 9, 15), (9, 15, 19), (10, 11, 20), (10, 12, 17),
   (10, 17, 20), (11, 16, 18), (11, 16, 20), (12, 13, 17), (13, 17, 21)]

/-- The points of `Z` with a label in `S` form a face of the convex hull of `Z`: there is a plane
`⟨u, p⟩ = c` with all points of `Z` on one side, `⟨u, Z i⟩ ≤ c`, that contains the points with a
label in `S` and no other point of `Z`, and `S` is not empty. Here `inner ℝ u p` is the inner
product `⟨u, p⟩` of `ℝ³`. -/
def IsFace (Z : Fin 22 → Point) (S : Set (Fin 22)) : Prop :=
  S.Nonempty ∧ ∃ (u : Point) (c : ℝ), u ≠ 0 ∧
    ∀ i, inner ℝ u (Z i) ≤ c ∧ (inner ℝ u (Z i) = c ↔ i ∈ S)

/-- The convex hull of `Z` is a polyhedron with the 22 vertices `Z 0, …, Z 21`, the 60 edges of the
list `edges` and the 40 triangular faces of the list `triangles`: the faces of `Z` are its single
points, the pairs of `edges` and the triples of `triangles`, and no other sets. -/
def IsPolyhedron (Z : Fin 22 → Point) : Prop :=
  ∀ S : Set (Fin 22), IsFace Z S ↔
    (∃ i, S = {i}) ∨ (∃ i j, (i, j) ∈ edges ∧ S = {i, j}) ∨
      (∃ i j k, (i, j, k) ∈ triangles ∧ S = {i, j, k})

/-! ## The main theorem -/

/-- A decimal number with 104 decimal places, which approximates the parameter `s` of the theorem
from below. -/
def s₀ : ℝ :=
  0.19970166517668889656583961676107747066314733193793134955752198586582869743740721547002023751808879762531

/-- A decimal number with 100 decimal places, which approximates the minimal energy from below. -/
def E₀ : ℝ :=
  185.2875361493075820439972069804450494360170581386917387900206671648622005129454133833821554599740780225

/-- **The Thomson problem for 22 points.** There is a real number `s` with the following
properties.

* `s` lies strictly between `s₀` and `s₀ + 10⁻¹⁰⁴`, so that the digits of `s₀` are the first 104
  decimal places of `s`.
* `s` is the only critical parameter: it is the only number `t` between `0.1996` and `0.1998` at
  which the derivative of the function `E(X(t))` vanishes. This determines `s`.
* `X(s)` is a configuration of 22 distinct points on the unit sphere, every such configuration `Y`
  satisfies `E(X(s)) ≤ E(Y)`, and equality holds exactly when `Y` arises from `X(s)` by an
  orthogonal transformation and a relabelling of the points.
* The symmetry group of `X(s)` is the full symmetry group `T_d` of the tetrahedron: the 24 maps
  `symmetry σ k` map the set of the points of `X(s)` onto itself, and they are the only orthogonal
  transformations with this property.
* The convex hull of `X(s)` is a polyhedron with 22 vertices, 60 edges and 40 triangular faces: a
  plane that has all points of `X(s)` on one side and contains one of them contains exactly one of
  them, or the two points of one of the 60 edges, or the three points of one of the 40 triangles,
  and each of these sets occurs.
* The minimal energy `E(X(s))` lies strictly between `E₀` and `E₀ + 10⁻¹⁰⁰`, so that the digits of
  `E₀` are its first 100 decimal places.

Every minimizer arises from `X(s)` by an orthogonal transformation and a relabelling of the
points, so that its symmetry group and its convex hull arise from those of `X(s)` by the same
orthogonal transformation. -/
theorem thomson_22_points :
    ∃ s : ℝ,
      s₀ < s ∧ s < s₀ + 1 / 10 ^ 104 ∧
      (∀ t, IsCriticalParameter t ↔ t = s) ∧
      IsUniqueMinimizer (X s) ∧
      HasSymmetryGroupTd (X s) ∧
      IsPolyhedron (X s) ∧
      E₀ < E (X s) ∧ E (X s) < E₀ + 1 / 10 ^ 100 := by
  sorry

end Thomson22
