import T22.LocalForms
import CAP.PSD.Dominant
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Lean4CAP strict row tests for the local dyadic preconditioners.
No inverse of either witness is assumed. -/
namespace T22.Local
open Matrix Finset
open scoped Matrix
noncomputable section

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

variable {n : ℕ}

def square (x : Vec n) : ℝ := ∑ i, x i ^ 2
def form (M : Mat n) (x : Vec n) : ℝ := ∑ i, ∑ j, x i * M i j * x j

structure Rows (M : Mat n) : Prop where
  symm : ∀ i j, M i j = M j i
  bound : ∀ i, (∑ j, if j = i then 0 else |M i j|) < M i i

theorem Rows.nonneg {M : Mat n} (h : Rows M) (x : Vec n) : 0 ≤ form M x := by
  simpa only [dotProduct, mulVec, star_trivial, Pi.star_apply, Finset.mul_sum, mul_assoc, form]
    using (CAP.PSD.posDef_of_dominant M h.symm h.bound).posSemidef.dotProduct_mulVec_nonneg x

theorem square_nonneg (x : Vec n) : 0 ≤ square x := sum_nonneg fun _ _ => sq_nonneg _

theorem square_zero {x : Vec n} (h : square x ≤ 0) : x = 0 :=
  funext fun i => sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (s := univ)
    (f := fun k => x k ^ 2) (fun _ _ => sq_nonneg _)).mp (le_antisymm h (square_nonneg x)) i
      (mem_univ i))

/-- The matrix `A` is the excess of the preconditioned quadratic form over the identity. -/
structure Precondition (q : Vec n → ℝ) (B A : Mat n) : Prop where
  identity : ∀ z, q (B *ᵥ z) = square z + form A z
  positive : Rows A

theorem Precondition.lower {q : Vec n → ℝ} {B A : Mat n} (hp : Precondition q B A)
    (z : Vec n) : square z ≤ q (B *ᵥ z) :=
  (le_add_of_nonneg_right (hp.positive.nonneg z)).trans_eq (hp.identity z).symm

theorem Precondition.exists_preimage {q : Vec n → ℝ} {B A : Mat n}
    (hp : Precondition q B A) (x : Vec n) : ∃ z, B *ᵥ z = x ∧ square z ≤ q x :=
  have q0 : q 0 = 0 := by simpa [form, square] using hp.identity 0
  have hk : ∀ z, B *ᵥ z = 0 → z = 0 := fun z hz =>
    square_zero ((hp.lower z).trans_eq ((congrArg q hz).trans q0))
  have inj : Function.Injective B.mulVecLin :=
    fun z w e => sub_eq_zero.mp <| hk (z - w)
      ((Matrix.mulVec_sub B z w).trans (sub_eq_zero.mpr e))
  let ⟨z,hz⟩ := LinearMap.surjective_of_injective inj x
  ⟨z, hz, (hp.lower z).trans_eq (congrArg q hz)⟩

def unstack : Fin 66 ≃ Fin 22 × Fin 3 := (@finProdFinEquiv 22 3).symm
def flat (d : Config) : Vec 66 := fun k => d (unstack k).1 (unstack k).2
def inflate (v : Vec 66) : Config := fun i => WithLp.toLp 2 fun j => v (unstack.symm (i,j))

theorem inflate_flat (d : Config) : inflate (flat d) = d := by
  ext i j
  simp [inflate, flat]

theorem flat_size (d : Config) : square (flat d) = sizeSq d :=
  calc
    _ = ∑ a : Fin 22 × Fin 3, d a.1 a.2 ^ 2 := Equiv.sum_comp unstack (fun a => d a.1 a.2 ^ 2)
    _ = _ := by simp [Fintype.sum_prod_type, sizeSq, EuclideanSpace.real_norm_sq_eq]

end
end T22.Local
