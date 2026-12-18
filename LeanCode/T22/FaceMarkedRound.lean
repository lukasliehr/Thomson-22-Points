import T22.FaceMarkedSOS

/-! The residual is estimated in the event coordinate. The verification
of its coefficients still uses the common product coordinate. The extra
precision covers the larger coefficients in this change of variables. -/
noncomputable section
namespace T22.Labelled.Seal.Marked
open T22.Labelled.Kronecker Entry Factory MvPolynomial Finset
open scoped RealInnerProductSpace

namespace Piece

def rounded (p : ℕ) (x : Entry) : Entry :=
  total (fun d => (rat (signed 160 p d) (2^138)).times (cheb x d)) 20

def tailPoly (p : ℕ) (u : Poly) : Poly :=
  ∑ d ∈ range 20, C ((signed 160 p d : ℝ) / 2^138) * CAP.Wsos.tV u d

theorem rounded_eq (p : ℕ) {x : Entry} {u : Poly} (h : Models pairLayout x u) :
    Models pairLayout (rounded p x) (tailPoly p u) :=
  Models.total (q := fun d => C ((signed 160 p d : ℝ) / 2^138) * CAP.Wsos.tV u d)
    20 fun _ _ =>
      ((Models.rat _ _ (by norm_num : 0 < (2:ℕ)^138)).times
        (h.cheb _)).congr (by simp only [Nat.cast_pow,Nat.cast_ofNat])

def debit (p : ℕ) : ℤ := Digits.total (fun d => Digits.lowerDigit d (signed 160 p d)) 20

theorem debit_le (p : ℕ) {x : Vector3} {u : Poly} (hx : |eval x u| ≤ 1) :
    (debit p : ℝ) / 2^138 ≤ eval x (tailPoly p u) :=
  have h (d : ℕ) : (Digits.lowerDigit d (signed 160 p d) : ℝ) / 2^138 ≤
      ((signed 160 p d : ℝ) / 2^138) * CAP.Wsos.tV (eval x u) d :=
    if e : d = 0 then by simp [Digits.lowerDigit,e,CAP.Wsos.tV]
    else
      have he : |(signed 160 p d : ℝ) * CAP.Wsos.tV (eval x u) d| ≤ |(signed 160 p d : ℝ)| :=
        (abs_mul _ _).trans_le ((mul_le_mul_of_nonneg_left
          (CAP.Wsos.abs_tV_le hx d) (abs_nonneg _)).trans_eq (mul_one _))
      by simpa only [Digits.lowerDigit,if_neg e,Int.cast_neg,Int.cast_abs,div_mul_eq_mul_div] using
           div_le_div_of_nonneg_right (abs_le.mp he).1 (by norm_num : (0:ℝ) ≤ 2^138)
  by simpa only [debit,Digits.total_eq,Int.cast_sum,sum_div,tailPoly,map_sum,map_mul,eval_C,
      CAP.Wsos.map_tV] using sum_le_sum (s := range 20) (fun d _ => h d)

def precise (a x : Entry) (p : ℕ) : Bool :=
  let v := a.minus (rounded p x)
  Digits.check pairLayout 20 v &&
    decide (0 ≤ Digits.score pairLayout.W 20 v.num * 2^138 + debit p * v.den)

theorem precise_lower {F : Poly} {a : Entry} {p : ℕ} (hm : Models pairLayout a F)
    {x : Entry} {u : Poly} (hu : Models pairLayout x u)
    (h : precise a x p = true) {y : Vector3} (hy : Cube y) (hx : |eval y u| ≤ 1) :
    0 ≤ eval y F :=
  let ⟨hc,ht⟩ := Bool.and_eq_true_iff.mp h
  let v := a.minus (rounded p x)
  have hp := hm.minus (rounded_eq p hu)
  have h₁ : (Digits.score pairLayout.W 20 v.num : ℝ) ≤
      (v.den:ℝ) * (eval y F - eval y (tailPoly p u)) :=
    by simpa only [map_sub] using! Digits.bound hp pairSound hc hy
  have h₂ : 0 ≤ Digits.score pairLayout.W 20 v.num * (2:ℝ)^138 + (debit p:ℝ)*v.den :=
    by exact_mod_cast of_decide_eq_true ht
  have hv : (0:ℝ) < v.den := Nat.cast_pos.mpr hp.1
  (mul_le_mul_iff_right₀ hv).mp
    (by linarith only [h₁,h₂,mul_le_mul_of_nonneg_left (debit_le p hx) hv.le])

end Piece
end T22.Labelled.Seal.Marked
