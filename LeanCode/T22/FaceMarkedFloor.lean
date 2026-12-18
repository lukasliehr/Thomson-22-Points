import T22.RankMarkedPair
import T22.FaceMarkedNumbers
import T22.RefStrongTail

/-! A uniform calculation over the 34 product bands. A downward
adjustment to the constant of each polynomial leaves a positive
squared-price residual. The packed signs also check the entire
rounding error of the Chebyshev remainder. -/
noncomputable section
namespace T22.Labelled.Seal.Marked
open T22.Labelled.Kronecker Entry Factory MvPolynomial Finset
open scoped RealInnerProductSpace

namespace Minor
open CAP.Wsos (Params)

def layout : Params := ⟨384,40,1600,62401,39,0,0,0,0,0,0,0,0,0,0⟩

theorem sound : Sound layout :=
  have h : CAP.Wsos.LayoutInj 39 40 1600 := fun a b c a' b' c' h h' he =>
    have h₀ : a = a' := by omega
    have h₁ : b = b' := by omega
    ⟨h₀,h₁,by omega⟩
  ⟨h,by decide,by decide,by decide,by decide⟩

def axisAt (P : Params) (b : ℕ) :=
  let d := axis b
  (rat d.1 d.2.2).plus ((rat d.2.1 d.2.2).times (variableAt P 0))

def quoteAt (P : Params) (b : ℕ) : Entry :=
  total (fun d => (rat (signed 64 (prices b) d) (2^60)).times ((variableAt P 0).power d)) 20

def poly (b : ℕ) : Poly :=
  ∑ d ∈ range 20, C ((signed 64 (prices b) d : ℝ) / 2^60) * X 0 ^ d

theorem quote_eq (P : Params) (b : ℕ) : Models P (quoteAt P b) (poly b) :=
  Models.total (q := fun d => C ((signed 64 (prices b) d : ℝ) / 2^60) * X 0 ^ d)
    20 fun _ _ => ((Models.rat _ _ (by norm_num : 0 < (2:ℕ)^60)).times
      ((Models.variableAt 0).power _)).congr (by simp only [Nat.cast_pow,Nat.cast_ofNat])

def rounded (p : ℕ) : Entry :=
  total (fun d => (rat (signed 80 p d) (2^85)).times (cheb (variableAt layout 0) d)) 40

def tailPoly (p : ℕ) : Poly :=
  ∑ d ∈ range 40, C ((signed 80 p d : ℝ) / 2^85) * CAP.Wsos.tV (X 0) d

theorem rounded_eq (p : ℕ) : Models layout (rounded p) (tailPoly p) :=
  Models.total (q := fun d => C ((signed 80 p d : ℝ) / 2^85) * CAP.Wsos.tV (X 0) d)
    40 fun _ _ =>
      ((Models.rat _ _ (by norm_num : 0 < (2:ℕ)^85)).times
        ((Models.variableAt 0).cheb _)).congr (by simp only [Nat.cast_pow,Nat.cast_ofNat])

def debit (p : ℕ) : ℤ := Digits.total (fun d => Digits.lowerDigit d (signed 80 p d)) 40

theorem debit_le (p : ℕ) {x : Vector3} (hx : Cube x) :
    (debit p : ℝ) / 2^85 ≤ eval x (tailPoly p) :=
  have h (d : ℕ) : (Digits.lowerDigit d (signed 80 p d) : ℝ) / 2^85 ≤
      ((signed 80 p d : ℝ) / 2^85) * CAP.Wsos.tV (x 0) d :=
    if e : d = 0 then by simp [Digits.lowerDigit,e,CAP.Wsos.tV]
    else
      have he : |(signed 80 p d : ℝ) * CAP.Wsos.tV (x 0) d| ≤ |(signed 80 p d : ℝ)| :=
        (abs_mul _ _).trans_le ((mul_le_mul_of_nonneg_left
          (CAP.Wsos.abs_tV_le (hx 0) d) (abs_nonneg _)).trans_eq (mul_one _))
      by simpa only [Digits.lowerDigit,if_neg e,Int.cast_neg,Int.cast_abs,div_mul_eq_mul_div] using
           div_le_div_of_nonneg_right (abs_le.mp he).1 (by norm_num : (0:ℝ) ≤ 2^85)
  by simpa only [debit,Digits.total_eq,Int.cast_sum,sum_div,tailPoly,map_sum,map_mul,eval_C,
      CAP.Wsos.map_tV,eval_X] using sum_le_sum (s := range 40) (fun d _ => h d)

def precise (a : Entry) (p : ℕ) : Bool :=
  let v := a.minus (rounded p)
  Digits.check layout 40 v &&
    decide (0 ≤ Digits.score layout.W 40 v.num * 2^85 + debit p * v.den)

theorem precise_lower {F : Poly} {a : Entry} {p : ℕ} (hm : Models layout a F)
    (h : precise a p = true) {x : Vector3} (hx : Cube x) :
    0 ≤ eval x F :=
  let ⟨hc,ht⟩ := Bool.and_eq_true_iff.mp h
  let v := a.minus (rounded p)
  have hp := hm.minus (rounded_eq p)
  have h₁ : (Digits.score layout.W 40 v.num : ℝ) ≤
      (v.den:ℝ) * (eval x F - eval x (tailPoly p)) :=
    by simpa only [map_sub] using! Digits.bound hp sound hc hx
  have h₂ : 0 ≤ Digits.score layout.W 40 v.num * (2:ℝ)^85 + (debit p:ℝ)*v.den :=
    by exact_mod_cast of_decide_eq_true ht
  have hv : (0:ℝ) < v.den := Nat.cast_pos.mpr hp.1
  (mul_le_mul_iff_right₀ hv).mp
    (by linarith only [h₁,h₂,mul_le_mul_of_nonneg_left (debit_le p hx) hv.le])

def check (b : ℕ) :=
  precise ((integer 4).minus (((integer 2).minus ((integer 2).times (axisAt layout b))).times
    ((quoteAt layout b).power 2))) (residuals b)

set_option maxRecDepth 40000
set_option maxHeartbeats 10000000
theorem checked : ∀ b, check b = true
  | 0 => by decide +kernel
  | 1 => by decide +kernel
  | 2 => by decide +kernel
  | 3 => by decide +kernel
  | 4 => by decide +kernel
  | 5 => by decide +kernel
  | 6 => by decide +kernel
  | 7 => by decide +kernel
  | 8 => by decide +kernel
  | 9 => by decide +kernel
  | 10 => by decide +kernel
  | 11 => by decide +kernel
  | 12 => by decide +kernel
  | 13 => by decide +kernel
  | 14 => by decide +kernel
  | 15 => by decide +kernel
  | 16 => by decide +kernel
  | 17 => by decide +kernel
  | 18 => by decide +kernel
  | 19 => by decide +kernel
  | 20 => by decide +kernel
  | 21 => by decide +kernel
  | 22 => by decide +kernel
  | 23 => by decide +kernel
  | 24 => by decide +kernel
  | 25 => by decide +kernel
  | 26 => by decide +kernel
  | 27 => by decide +kernel
  | 28 => by decide +kernel
  | 29 => by decide +kernel
  | 30 => by decide +kernel
  | 31 => by decide +kernel
  | 32 => by decide +kernel
  | 33 => by decide +kernel
  | _+34 => by change check 34 = true;decide +kernel

theorem quote_bound (w : ℕ) (i j : Label) {x : Vector3} (hx : Cube x)
    {d : ℝ} (hd : 0 < d) (h : d^2 = 2 - 2 * eval x ((segment w i j).affine 0)) :
    eval x (poly (tag w i j)) ≤ 2*d⁻¹ := by
  have e := precise_lower ((Models.integer 4).minus ((Models.two.minus
    (Models.two.times (product_eq layout w i j 0))).times
    ((quote_eq layout (tag w i j)).power 2))) (checked (tag w i j)) hx
  simp only [map_sub,map_mul,map_ofNat,Nat.cast_ofNat,map_pow,← h] at e
  rw [← div_eq_mul_inv,le_div_iff₀ hd]
  nlinarith only [e,sq_nonneg (eval x (poly (tag w i j))*d-2)]

end Minor
end T22.Labelled.Seal.Marked
#print axioms T22.Labelled.Seal.Marked.Minor.quote_bound
