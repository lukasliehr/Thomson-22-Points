import Mathlib
import T22.Classify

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

All definitions needed to read the statement are included here.
This companion supplies the complete proof of the statement in `Showcase.lean`.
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

/-! ## The proof

The library `T22` proves the theorem for the configuration `T22.P`, with the energy `T22.energy`,
the symmetries `(T22.Sym.motion u).iso` and the faces `T22.faces`. The lemmas below translate
these into the definitions of this file. -/

/-- The configuration `X s` is the configuration `T22.P s` of the proof. -/
theorem X_eq : X = T22.P := by
  funext s
  simp only [X, T22.P, one_div]

/-- The energy is the energy of the proof. -/
theorem E_eq : E = T22.energy := by
  funext Y
  simp only [E, T22.energy, Finset.sum_filter, one_div]

/-- The critical parameters are the critical points of the proof. -/
theorem isCriticalParameter_iff (t : ℝ) : IsCriticalParameter t ↔ T22.critical t := by
  have e : (fun t => E (X t)) = T22.F := by
    rw [X_eq, E_eq]
    rfl
  have h₁ : (0.1996 : ℝ) = 1996 / 10000 := by norm_num
  have h₂ : (0.1998 : ℝ) = 1998 / 10000 := by norm_num
  unfold IsCriticalParameter T22.critical
  rw [e, h₁, h₂, Set.mem_Icc, and_assoc]

/-! ### The symmetry group

The library describes the symmetries of `T22.P s` as the 24 transformations
`(T22.Sym.motion u).iso`, which are products of the three transformations `T22.Local.R`,
`T22.Local.D` and `T22.Local.H`. Each of these three is a map `symmetry σ k`, and the maps
`symmetry σ k` are closed under composition. So each of the 24 transformations is a map
`symmetry σ k`. They are 24 different transformations, and there are 24 pairs `(σ, k)`: so every
map `symmetry σ k` is one of them. -/

/-- The coordinate `c` of the point `symmetry σ k p`. -/
theorem symmetry_apply (σ : Equiv.Perm (Fin 3)) (k : Fin 4) (p : Point) (c : Fin 3) :
    symmetry σ k p c = signs k c * p (σ c) := by
  fin_cases c <;> rfl

/-- The four changes of signs as integers. -/
def signsInt : Fin 4 → Fin 3 → ℤ :=
  ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

theorem signs_eq (k : Fin 4) (c : Fin 3) : signs k c = (signsInt k c : ℝ) := by
  fin_cases k <;> fin_cases c <;> simp [signs, signsInt]

/-- The changes of signs are closed under products and under permutations of the coordinates.
The kernel decides this for the 27 maps of `0, 1, 2` into itself. -/
theorem signsInt_comp : ∀ f : Fin 3 → Fin 3, Function.Injective f → ∀ k l : Fin 4,
    ∃ m : Fin 4, ∀ c : Fin 3, signsInt k c * signsInt l (f c) = signsInt m c := by
  decide +kernel

/-- The composition of two of the 24 maps is one of them. -/
theorem symmetry_comp (σ τ : Equiv.Perm (Fin 3)) (k l : Fin 4) :
    ∃ m, symmetry σ k ∘ symmetry τ l = symmetry (σ.trans τ) m := by
  obtain ⟨m, hm⟩ := signsInt_comp σ σ.injective k l
  refine ⟨m, funext fun p => PiLp.ext fun c => ?_⟩
  have h := congrArg (fun z : ℤ => (z : ℝ)) (hm c)
  simp only [Int.cast_mul] at h
  simp only [Function.comp_apply, symmetry_apply, signs_eq, Equiv.trans_apply]
  rw [← h]
  ring

/-- A map of `ℝ³` is one of the 24 maps `symmetry σ k`. -/
def IsTetrahedral (f : Point → Point) : Prop :=
  ∃ σ k, f = symmetry σ k

theorem IsTetrahedral.comp {f g : Point → Point} (hf : IsTetrahedral f) (hg : IsTetrahedral g) :
    IsTetrahedral (f ∘ g) := by
  obtain ⟨σ, k, rfl⟩ := hf
  obtain ⟨τ, l, rfl⟩ := hg
  obtain ⟨m, hm⟩ := symmetry_comp σ τ k l
  exact ⟨_, m, hm⟩

theorem isTetrahedral_id : IsTetrahedral (T22.Sym.idMotion.iso : Point → Point) :=
  ⟨1, 0, funext fun p => PiLp.ext fun c => by
    rw [symmetry_apply]
    fin_cases c <;> simp [T22.Sym.idMotion, signs]⟩

/-- `T22.Local.R` permutes the coordinates cyclically. -/
theorem isTetrahedral_R : IsTetrahedral (T22.Sym.rot.iso : Point → Point) :=
  ⟨finRotate 3, 0, funext fun p => PiLp.ext fun c => by
    rw [symmetry_apply]
    fin_cases c <;> simp [T22.Sym.rot, T22.Local.R_apply, signs]⟩

/-- `T22.Local.D` changes the signs of the last two coordinates. -/
theorem isTetrahedral_D : IsTetrahedral (T22.Sym.flip.iso : Point → Point) :=
  ⟨1, 1, funext fun p => PiLp.ext fun c => by
    rw [symmetry_apply]
    fin_cases c <;> simp [T22.Sym.flip, T22.Local.D_apply, signs]⟩

/-- `T22.Local.H` exchanges the first and the last coordinate and changes their signs. -/
theorem isTetrahedral_H : IsTetrahedral (T22.Sym.swap.iso : Point → Point) :=
  ⟨Equiv.swap 0 2, 2, funext fun p => PiLp.ext fun c => by
    have h₁ : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
    rw [symmetry_apply]
    fin_cases c <;> simp [T22.Sym.swap, T22.Local.H_apply, signs, h₁]⟩

theorem isTetrahedral_trans {g h : T22.Sym.Motion} (hg : IsTetrahedral g.iso)
    (hh : IsTetrahedral h.iso) : IsTetrahedral (g.trans h).iso :=
  hh.comp hg

/-- Each of the 24 transformations of the proof is a map `symmetry σ k`. -/
theorem isTetrahedral_motion (u : T22.Sym.Code) : IsTetrahedral (T22.Sym.motion u).iso := by
  obtain ⟨t, a, b, c⟩ := u
  have hflip (a : Bool) :
      IsTetrahedral (if a then T22.Sym.flip else T22.Sym.idMotion).iso := by
    cases a
    exacts [isTetrahedral_id, isTetrahedral_D]
  have hswap (c : Bool) :
      IsTetrahedral (if c then T22.Sym.swap else T22.Sym.idMotion).iso := by
    cases c
    exacts [isTetrahedral_id, isTetrahedral_H]
  have hturn : IsTetrahedral (T22.Sym.turn t).iso := by
    fin_cases t
    exacts [isTetrahedral_id, isTetrahedral_R, isTetrahedral_trans isTetrahedral_R isTetrahedral_R]
  exact isTetrahedral_trans (isTetrahedral_trans (isTetrahedral_trans
    (isTetrahedral_trans (hflip a) isTetrahedral_R) (hflip b)) hturn) (hswap c)

/-- Each of the 24 maps `symmetry σ k` is one of the 24 transformations of the proof: these are
24 different transformations (`T22.Sym.realize_inj`), and there are 24 pairs `(σ, k)`. -/
theorem exists_motion {s : ℝ} (hs : s ∈ Set.Icc (1996 / 10000 : ℝ) (1998 / 10000))
    (σ : Equiv.Perm (Fin 3)) (k : Fin 4) :
    ∃ u : T22.Sym.Code, ⇑(T22.Sym.motion u).iso = symmetry σ k := by
  choose φ ψ h using isTetrahedral_motion
  have inj : Function.Injective fun u => (φ u, ψ u) := by
    intro u v e
    have e₁ : φ u = φ v := congrArg Prod.fst e
    have e₂ : ψ u = ψ v := congrArg Prod.snd e
    refine T22.Sym.realize_inj hs (Subtype.ext (DFunLike.coe_injective ?_))
    change ⇑(T22.Sym.motion u).iso = ⇑(T22.Sym.motion v).iso
    rw [h u, h v, e₁, e₂]
  have card : Fintype.card T22.Sym.Code = Fintype.card (Equiv.Perm (Fin 3) × Fin 4) := by
    simp [T22.Sym.Code, Fintype.card_perm, Nat.factorial]
  obtain ⟨u, hu⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj, card⟩).2 (σ, k)
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj (hu : (φ u, ψ u) = (σ, k))
  exact ⟨u, by rw [h u, h₁, h₂]⟩

/-- The symmetry group, from `T22.Sym.realize` and `T22.Sym.realize_surj`. -/
theorem hasSymmetryGroupTd {s : ℝ} (hs : s ∈ Set.Icc (1996 / 10000 : ℝ) (1998 / 10000)) :
    HasSymmetryGroupTd (T22.P s) := by
  refine ⟨fun σ k => ?_, fun U hU => ?_⟩
  · obtain ⟨u, hu⟩ := exists_motion hs σ k
    rw [← hu, IsSymmetry, ← Set.range_comp]
    exact (T22.Sym.realize s u).property
  · have hmem : Set.range (⇑U ∘ T22.P s) = Set.range (T22.P s) := by
      rw [IsSymmetry, ← Set.range_comp] at hU
      exact hU
    obtain ⟨u, hu⟩ := T22.Sym.realize_surj hs ⟨U, hmem⟩
    have e : (T22.Sym.motion u).iso = U := congrArg Subtype.val hu
    obtain ⟨σ, k, h⟩ := isTetrahedral_motion u
    exact ⟨σ, k, e ▸ h⟩

/-! ### The polyhedron -/

/-- The pairs of the list `edges` are the edges of the proof. The kernel compares the two lists. -/
theorem edges_eq :
    (edges.map fun p => ({p.1, p.2} : Finset (Fin 22))).toFinset = T22.Face.pairFaces := by
  decide +kernel

theorem mem_edges_iff (t : Finset (Fin 22)) :
    t ∈ T22.Face.pairFaces ↔ ∃ i j, (i, j) ∈ edges ∧ t = {i, j} := by
  rw [← edges_eq, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.1, p.2, hp, rfl⟩
  · rintro ⟨i, j, hij, rfl⟩
    exact ⟨(i, j), hij, rfl⟩

/-- The triples of the list `triangles` are the triangles of the proof. -/
theorem triangles_eq :
    (triangles.map fun p => ({p.1, p.2.1, p.2.2} : Finset (Fin 22))).toFinset =
      T22.Face.triFaces := by
  decide +kernel

theorem mem_triangles_iff (t : Finset (Fin 22)) :
    t ∈ T22.Face.triFaces ↔ ∃ i j k, (i, j, k) ∈ triangles ∧ t = {i, j, k} := by
  rw [← triangles_eq, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.1, p.2.1, p.2.2, hp, rfl⟩
  · rintro ⟨i, j, k, hijk, rfl⟩
    exact ⟨(i, j, k), hijk, rfl⟩

/-- A finite set of labels is a face if and only if it belongs to the faces of the proof. -/
theorem isFace_coe (s : ℝ) (t : Finset (Fin 22)) :
    IsFace (T22.P s) (t : Set (Fin 22)) ↔ t ∈ T22.faces s := by
  simp only [IsFace, T22.faces, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
    true_and, Finset.coe_nonempty, Finset.mem_coe]
  constructor
  · rintro ⟨ht, u, c, hu, hall⟩
    exact ⟨ht, u, c, hu, fun i => (hall i).1, fun i => (hall i).2.symm⟩
  · rintro ⟨ht, u, c, hu, hle, heq⟩
    exact ⟨ht, u, c, hu, fun i => ⟨hle i, (heq i).symm⟩⟩

/-- Every point of a configuration is a face: the plane that touches the sphere at this point
contains no other point of the sphere. -/
theorem singleton_mem_faces {s : ℝ} (hP : T22.admissible (T22.P s)) (i : Fin 22) :
    ({i} : Finset (Fin 22)) ∈ T22.faces s := by
  rw [← isFace_coe]
  refine ⟨⟨i, by simp⟩, T22.P s i, 1, ?_, fun j => ⟨?_, ?_⟩⟩
  · intro h0
    have h := hP.2 i
    rw [h0, norm_zero] at h
    exact zero_ne_one h
  · have h := real_inner_le_norm (T22.P s i) (T22.P s j)
    rwa [hP.2 i, hP.2 j, mul_one] at h
  · rw [inner_eq_one_iff_of_norm_eq_one (hP.2 i) (hP.2 j)]
    simp only [Finset.coe_singleton, Set.mem_singleton_iff]
    exact ⟨fun h => (hP.1 h).symm, fun h => h ▸ rfl⟩

/-- The polyhedron, from the classification of the faces in `T22.Face`: the faces with two points
are the edges (`candidate_pair_faces`), the faces with three points are the triangles
(`candidate_tri_faces`), and no face has more than three points (`face_counts`). -/
theorem isPolyhedron {s : ℝ} (hs : s ∈ Set.Icc (1996 / 10000 : ℝ) (1998 / 10000)) :
    IsPolyhedron (T22.P s) := by
  have hP : T22.admissible (T22.P s) := T22.admissible_P hs
  have h₂ : (T22.faces s).filter (fun S => S.card = 2) = T22.Face.pairFaces :=
    Finset.coe_injective ((T22.faces_as_support s (by decide : 0 < 2)).trans
      (T22.Face.candidate_pair_faces hs hP.2))
  have h₃ : (T22.faces s).filter (fun S => S.card = 3) = T22.Face.triFaces :=
    Finset.coe_injective ((T22.faces_as_support s (by decide : 0 < 3)).trans
      (T22.Face.candidate_tri_faces hs))
  intro S
  obtain ⟨t, rfl⟩ : ∃ t : Finset (Fin 22), (t : Set (Fin 22)) = S :=
    ⟨(Set.toFinite S).toFinset, Set.Finite.coe_toFinset _⟩
  have coe1 (i : Fin 22) : (t : Set (Fin 22)) = {i} ↔ t = {i} := by
    rw [← Finset.coe_singleton, Finset.coe_inj]
  have coe2 (i j : Fin 22) : (t : Set (Fin 22)) = {i, j} ↔ t = {i, j} := by
    rw [← Finset.coe_pair, Finset.coe_inj]
  have coe3 (i j k : Fin 22) : (t : Set (Fin 22)) = {i, j, k} ↔ t = {i, j, k} := by
    rw [← Finset.coe_inj]
    push_cast
    rfl
  simp only [coe1, coe2, coe3, ← mem_edges_iff, ← mem_triangles_iff]
  rw [isFace_coe]
  constructor
  · intro ht
    have h3 : t.card ≤ 3 := (T22.face_counts hs hP.2).2.2 t ht
    have h0 : 0 < t.card :=
      Finset.card_pos.mpr (Finset.coe_nonempty.mp ((isFace_coe s t).mpr ht).1)
    rcases (by omega : t.card = 1 ∨ t.card = 2 ∨ t.card = 3) with c1 | c2 | c3
    · exact Or.inl (Finset.card_eq_one.mp c1)
    · exact Or.inr (Or.inl (h₂ ▸ Finset.mem_filter.mpr ⟨ht, c2⟩))
    · exact Or.inr (Or.inr (h₃ ▸ Finset.mem_filter.mpr ⟨ht, c3⟩))
  · rintro (⟨i, rfl⟩ | he | ht)
    · exact singleton_mem_faces hP i
    · exact (Finset.mem_filter.mp (h₂ ▸ he)).1
    · exact (Finset.mem_filter.mp (h₃ ▸ ht)).1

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
  -- The candidate: the critical parameter with its decimal places, the decimal places of the
  -- energy, and the fact that `T22.P s` is a configuration.
  obtain ⟨s, hs⟩ := T22.candidate
  -- The certificates and the analytic argument: `T22.P s` is the unique minimizer.
  have optimal : T22.Optimal s := T22.Census.verified.optimal hs
  have es : s₀ = T22.s₀ := by norm_num [s₀, T22.s₀]
  have eE : E₀ = T22.E₀ := by norm_num [E₀, T22.E₀]
  rw [X_eq, E_eq, es, eE]
  refine ⟨s, hs.lo, hs.hi, fun t => ?_, ?_, hasSymmetryGroupTd hs.crit.1, isPolyhedron hs.crit.1,
    hs.low, hs.high⟩
  · -- the critical parameter is unique
    rw [isCriticalParameter_iff]
    exact ⟨fun ht => hs.unique t ht, fun e => e ▸ hs.crit⟩
  · -- the global minimum and its uniqueness
    unfold IsUniqueMinimizer IsConfiguration
    rw [E_eq]
    refine ⟨⟨hs.valid.2, hs.valid.1⟩, fun Y hY => ?_⟩
    obtain ⟨hle, hiff⟩ := optimal Y ⟨hY.2, hY.1⟩
    refine ⟨hle, fun h => ?_, fun ⟨U, σ, hU⟩ => T22.energy_congruent ⟨U, σ, hU⟩⟩
    obtain ⟨U, σ, -, hU⟩ := hiff.mp h
    exact ⟨U, σ, hU⟩

end Thomson22

/-- info: 'Thomson22.thomson_22_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thomson22.thomson_22_points
