import T22.RefStrongTail
import T22.FaceSolidNumbers

/-! Four minorants of twice the inverse chord. A direct squared test
in the normalized inner product avoids a separate approximation theorem.
The rounded Chebyshev expansion only prices the remainder. -/
noncomputable section
namespace T22.Labelled.Seal.Solid
open T22.Labelled.Kronecker Entry Factory MvPolynomial Finset
open scoped RealInnerProductSpace

def point (b : ℕ) : Entry :=
  (rat (low b + high b) (2*den b)).plus
    ((rat (dist b) (2*den b)).times (variableAt pairLayout 0))

theorem point_eq (b : ℕ) :
    Models pairLayout (point b) ((seg b).prod.affine 0) :=
  let ⟨e,f,_,d,_⟩ := segment_eq b
  ((Models.rat _ _ (Nat.mul_pos (by decide : 0 < 2) d)).plus
    ((Models.rat _ _ (Nat.mul_pos (by decide : 0 < 2) d)).times (Models.variableAt _))).congr
      (by simp only [Span.affine,Int.cast_add,Int.cast_natCast,Nat.cast_mul,Nat.cast_ofNat,e,f])

def price (b : ℕ) : Entry :=
  total (fun d => (rat (signed 64 (floors b) d) (2^60)).times ((variableAt pairLayout 0).power d)) 15

def poly (b : ℕ) : Poly :=
  ∑ d ∈ range 15, C ((signed 64 (floors b) d : ℝ) / 2^60) * X 0 ^ d

theorem price_eq (b : ℕ) : Models pairLayout (price b) (poly b) :=
  Models.total (q := fun d => C ((signed 64 (floors b) d : ℝ) / 2^60) * X 0 ^ d)
    15 fun _ _ => ((Models.rat _ _ (by norm_num : 0 < (2:ℕ)^60)).times
      ((Models.variableAt 0).power _)).congr (by simp only [Nat.cast_pow,Nat.cast_ofNat])

def check (b : ℕ) :=
  Case.precise ((integer 4).minus (((integer 2).minus ((integer 2).times (point b))).times
    ((price b).power 2))) (residuals b) 0 0

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

theorem checked : ∀ b, b ≤ 4 → check b = true :=
  by intro b hb;interval_cases b <;> decide +kernel

theorem price_bound {b : ℕ} (hb : b ≤ 4) {x : Vector3} (hx : Cube x)
    {d : ℝ} (hd : 0 < d) (h : d^2 = 2 - 2 * eval x ((seg b).prod.affine 0)) :
    eval x (poly b) ≤ 2*d⁻¹ := by
  have e := Case.precise_lower
    ((Models.integer 4).minus ((Models.two.minus (Models.two.times (point_eq b))).times
      ((price_eq b).power 2))) (checked b hb) hx
  simp only [Nat.cast_zero,zero_div,zero_mul,neg_zero,map_sub,map_mul,map_ofNat,Nat.cast_ofNat,map_pow,← h] at e
  rw [← div_eq_mul_inv,le_div_iff₀ hd]
  nlinarith only [e,sq_nonneg (eval x (poly b)*d-2)]

end T22.Labelled.Seal.Solid
#print axioms T22.Labelled.Seal.Solid.price_bound
