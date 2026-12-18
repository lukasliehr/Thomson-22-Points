import T22.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Ring

/- Adapted for the contact graph of 22 points from the corresponding T17 map proofs. -/

/-! Oriented darts for a spherical map.  Both sides of an edge are kept,
    including on a bridge.  Faces are the cycles of the successor permutation. -/

noncomputable section
open Matrix Module
namespace T22.Drawing

abbrev Label := Fin 22

abbrev Dart (E : Type) := Bool × E

variable {E F : Type}

def rev (d : Dart E) : Dart E := (!d.1, d.2)
@[simp] theorem rev_rev (d : Dart E) : rev (rev d) = d := by simp [rev]

structure Map (E F : Type) where
  src : Dart E → Label
  face : Dart E → F
  step : Equiv.Perm (Dart E)
  src_onto : Function.Surjective src
  face_onto : Function.Surjective face
  step_src : ∀ d, src (step d) = src (rev d)
  step_face : ∀ d, face (step d) = face d
  src_cycle : ∀ d e, src d = src e → ∃ n : ℕ, (step ∘ rev)^[n] d = e
  face_cycle : ∀ d e, face d = face e → ∃ n : ℕ, (⇑step)^[n] d = e

/-- A local test for spherical layout.  An auxiliary fan has one triangle
    for each oriented edge, with common apex away from the graph.  K d e
    is the signed coverage of the point just to the left of dart d by the
    fan triangle on edge e.  The first rule is the jump across an edge.
    The second rule expresses that between successive darts only fan spokes
    are crossed, each with the two opposite endpoint incidence signs. -/
structure Fan [DecidableEq E] (M : Map E F) where
  K : Dart E → E → ℝ
  jump : ∀ e k, K (false,e) k - K (true,e) k = if k = e then 1 else 0
  turn : ∀ d, ∃ x : Label → ℝ, ∀ k, K (M.step d) k - K d k =
    x (M.src (false,k)) - x (M.src (true,k))

def grad {A : Type} [DecidableEq A] (lab : Dart E → A) : Matrix E A ℝ :=
  Matrix.of fun e a => (if lab (false,e) = a then 1 else 0) -
                         (if lab (true,e) = a then 1 else 0)

theorem grad_apply {A : Type} [DecidableEq A] [Fintype A]
    (lab : Dart E → A) (x : A → ℝ) (e : E) :
    (grad lab).mulVecLin x e = x (lab (false,e)) - x (lab (true,e)) := by
  simp [grad, mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, ite_mul]

theorem grad_ker {A : Type} [DecidableEq A] [Fintype A]
    (lab : Dart E → A) (x : A → ℝ) :
    x ∈ LinearMap.ker (grad lab).mulVecLin ↔ ∀ d, x (lab d) = x (lab (rev d)) :=
  ⟨fun h ⟨b,e⟩ =>
    have he := sub_eq_zero.mp ((grad_apply lab x e).symm.trans (congrFun (LinearMap.mem_ker.mp h) e))
    by cases b; exact he; exact he.symm,
   fun h => LinearMap.mem_ker.mpr (funext fun e =>
     (grad_apply lab x e).trans (sub_eq_zero.mpr (h (false,e))))⟩

theorem descend {A : Type} (lab : Dart E → A) (σ : Dart E → Dart E)
    (surj : Function.Surjective lab)
    (cyc : ∀ d e, lab d = lab e → ∃ n : ℕ, σ^[n] d = e)
    (x : Dart E → ℝ) (hx : ∀ d, x (σ d) = x d) :
    ∃ y : A → ℝ, ∀ d, y (lab d) = x d := by
  obtain ⟨s,hs⟩ := surj.hasRightInverse
  refine ⟨x ∘ s,fun d => ?_⟩
  have eqn : ∀ n : ℕ, x (σ^[n] d) = x d := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',hx,ih]
  obtain ⟨n,hn⟩ := cyc d (s (lab d)) (hs _).symm
  exact (congrArg x hn.symm).trans (eqn n)

def lift {A : Type} (lab : Dart E → A) : (A → ℝ) →ₗ[ℝ] (Dart E → ℝ) where
  toFun x := x ∘ lab
  map_add' _ _ := rfl
  map_smul' _ _ := rfl



def components (M : Map E F) : ℕ := finrank ℝ (LinearMap.ker (grad M.src).mulVecLin)

theorem components_pos (M : Map E F) : 0 < components M :=
  have he : (fun _ : Label => (1:ℝ)) ∈ LinearMap.ker (grad M.src).mulVecLin :=
    (grad_ker _ _).mpr fun _ => rfl
  finrank_pos_iff.mpr ⟨⟨⟨_,he⟩,0, fun h => by
    have e : (1:ℝ) = 0 := congrFun (congrArg Subtype.val h) 0
    exact one_ne_zero e⟩⟩


variable [Fintype F] [DecidableEq F]

theorem components_dual (M : Map E F) :
    components M = finrank ℝ (LinearMap.ker (grad M.face).mulVecLin) := by
  let A := LinearMap.ker (grad M.src).mulVecLin
  let B := LinearMap.ker (grad M.face).mulVecLin
  have eu : A.map (lift M.src) = B.map (lift M.face) := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      have he := (grad_ker _ _).mp hx
      obtain ⟨y,hy⟩ := descend M.face M.step M.face_onto M.face_cycle (x ∘ M.src) (fun d => by
        rw [Function.comp_apply,Function.comp_apply,M.step_src]; exact (he d).symm)
      exact ⟨y, (grad_ker _ _).mpr (fun d => by rw [hy,hy]; exact he d), funext hy⟩
    · rintro ⟨y,hy,rfl⟩
      have he := (grad_ker _ _).mp hy
      obtain ⟨x,hx⟩ := descend M.src (M.step ∘ rev) M.src_onto M.src_cycle
        (y ∘ M.face) (fun d => by
          simp only [Function.comp_apply, M.step_face]; exact (he d).symm)
      exact ⟨x, (grad_ker _ _).mpr (fun d => by rw [hx,hx]; exact he d), funext hx⟩
  have ea := (A.equivMapOfInjective (lift M.src) M.src_onto.injective_comp_right).finrank_eq
  have eb := (B.equivMapOfInjective (lift M.face) M.face_onto.injective_comp_right).finrank_eq
  rw [eu] at ea
  exact ea.trans eb.symm

end T22.Drawing

end

/-! Euler's identity from incidence matrices. The fan integrates an arbitrary
    circulation on the primal graph to a potential on its dual. -/

noncomputable section
open Matrix Module Finset
namespace T22.Drawing

variable {E F : Type} [Fintype E] [Fintype F] [DecidableEq E] [DecidableEq F]

omit [DecidableEq E] in
theorem boundary_zero (M : Map E F) :
    LinearMap.range (grad M.face).mulVecLin ≤ LinearMap.ker (grad M.src)ᵀ.mulVecLin := by
  rintro _ ⟨x,rfl⟩
  rw [LinearMap.mem_ker]
  ext v
  let f : Dart E → ℝ := fun d => (if M.src d = v then 1 else 0) * x (M.face d)
  have h : ∑ d, (f d - f (M.step d)) = 0 := by
    rw [sum_sub_distrib, Equiv.sum_comp, sub_self]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib] at h
  rw [Matrix.mulVecLin_apply]
  change (∑ i, (grad M.src)ᵀ v i * (grad M.face).mulVecLin x i) = 0
  refine Eq.trans (sum_congr rfl (fun e _ => ?_)) h
  rw [grad_apply]
  simp only [grad, Matrix.transpose_apply, Matrix.of_apply, f, M.step_src,
    M.step_face, rev, Bool.not_true, Bool.not_false]
  ring

theorem integrate (M : Map E F) (K : Fan M) (x : E → ℝ)
    (hx : x ∈ LinearMap.ker (grad M.src)ᵀ.mulVecLin) :
    x ∈ LinearMap.range (grad M.face).mulVecLin := by
  let f : Dart E → ℝ := fun d => ∑ k, K.K d k * x k
  have hf (d : Dart E) : f (M.step d) = f d := by
    obtain ⟨a,ha⟩ := K.turn d
    have h : (grad M.src)ᵀ *ᵥ x = 0 := LinearMap.mem_ker.mp hx
    have ht : x ⬝ᵥ (grad M.src) *ᵥ a = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, h, zero_dotProduct]
    apply sub_eq_zero.mp
    unfold f
    rw [← sum_sub_distrib]
    change ∑ k, x k * ((grad M.src).mulVecLin a) k = 0 at ht
    refine Eq.trans (sum_congr rfl (fun k _ => ?_)) ht
    rw [← sub_mul, ha, grad_apply, mul_comm]
  obtain ⟨a,ha⟩ := descend M.face M.step M.face_onto M.face_cycle f hf
  refine ⟨a,funext fun e => ?_⟩
  rw [grad_apply,ha,ha]
  unfold f
  simp [← sum_sub_distrib, ← sub_mul, K.jump]

theorem euler (M : Map E F) (K : Fan M) :
    22 + Fintype.card F = Fintype.card E + 2 * components M := by
  have eqn : LinearMap.range (grad M.face).mulVecLin = LinearMap.ker (grad M.src)ᵀ.mulVecLin :=
    le_antisymm (boundary_zero M) (integrate M K)
  have v : (grad M.src).rank + components M = 22 := by
    simpa [Matrix.rank, components,finrank_pi] using (grad M.src).mulVecLin.finrank_range_add_finrank_ker
  have f : (grad M.face).rank + components M = Fintype.card F := by
    rw [components_dual M]
    simpa [Matrix.rank,finrank_pi] using (grad M.face).mulVecLin.finrank_range_add_finrank_ker
  have e : (grad M.src).rank + (grad M.face).rank = Fintype.card E := by
    have t := (grad M.src)ᵀ.mulVecLin.finrank_range_add_finrank_ker
    rw [← eqn, finrank_pi] at t
    rw [← Matrix.rank_transpose (grad M.src)]
    exact t
  omega

end T22.Drawing

end
