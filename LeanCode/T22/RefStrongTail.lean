import T22.RefStrongLoss

/-! Extra pair precision for the degree-14 Legendre witnesses.
Extract a rounded Chebyshev polynomial at scale 2^72. The monomial
test still charges the entire discrepancy between it and the exact
rational polynomial of degree at most 29. -/

noncomputable section
namespace T22.Labelled.Seal.Case
open Factory T22.Labelled.Kronecker Entry Finset MvPolynomial
open scoped RealInnerProductSpace

variable (g : Case)

def correction (i j : Label) : ℕ := pick g.coeff (22*i.val+j.val)

def rounded (p : ℕ) : Entry :=
  total (fun d => (rat (signed 64 p d) (2^72)).times (cheb (variableAt pairLayout 0) d)) 30

def tailPoly (p : ℕ) : Poly :=
  ∑ d ∈ range 30, C ((signed 64 p d : ℝ) / 2^72) * CAP.Wsos.tV (X 0) d

theorem rounded_eq (p : ℕ) : Models pairLayout (rounded p) (tailPoly p) :=
  Models.total (q := fun d => C ((signed 64 p d : ℝ) / 2^72) * CAP.Wsos.tV (X 0) d)
    30 fun d _ =>
      ((Models.rat _ _ (by norm_num : 0 < (2:ℕ)^72)).times
        ((Models.variableAt 0).cheb d)).congr (by simp only [Nat.cast_pow,Nat.cast_ofNat])

def debit (p : ℕ) : ℤ := Digits.total (fun d => Digits.lowerDigit d (signed 64 p d)) 30

theorem debit_le (p : ℕ) {x : Vector3} (hx : Cube x) :
    (debit p : ℝ) / 2^72 ≤ eval x (tailPoly p) :=
  have h (d : ℕ) : (Digits.lowerDigit d (signed 64 p d) : ℝ) / 2^72 ≤
      ((signed 64 p d : ℝ) / 2^72) * CAP.Wsos.tV (x 0) d :=
    if e : d = 0 then by simp [Digits.lowerDigit,e,CAP.Wsos.tV]
    else
      have he : |(signed 64 p d : ℝ) * CAP.Wsos.tV (x 0) d| ≤ |(signed 64 p d : ℝ)| :=
        (abs_mul _ _).trans_le ((mul_le_mul_of_nonneg_left
          (CAP.Wsos.abs_tV_le (hx 0) d) (abs_nonneg _)).trans_eq (mul_one _))
      by simpa only [Digits.lowerDigit,if_neg e,Int.cast_neg,Int.cast_abs,div_mul_eq_mul_div] using
           div_le_div_of_nonneg_right (abs_le.mp he).1 (by norm_num : (0:ℝ) ≤ 2^72)
  by simpa only [debit,Digits.total_eq,Int.cast_sum,sum_div,tailPoly,map_sum,map_mul,eval_C,
      CAP.Wsos.map_tV,eval_X] using sum_le_sum (s := range 30) (fun d _ => h d)

def precise (a : Entry) (p b l : ℕ) : Bool :=
  let v := a.minus (rounded p)
  Digits.check pairLayout 30 v &&
    decide (-(Digits.score pairLayout.W 30 v.num * 2^72 + debit p * v.den)*10^30*2^60 ≤
      (b:ℤ)*l*v.den*2^72)

def finePair (i j : Label) : Bool :=
  precise (g.pairDifference i j) (g.correction i j) (g.led.loss i.val j.val) (first (tag g.q i j))

theorem precise_lower {F : Poly} {a : Entry} {p b l : ℕ} (hm : Models pairLayout a F)
    (h : precise a p b l = true) {x : Vector3} (hx : Cube x) :
    -((b:ℝ) / 10^30 * ((l:ℝ)/2^60)) ≤ eval x F :=
  let ⟨hc,ht⟩ := Bool.and_eq_true_iff.mp h
  let v := a.minus (rounded p)
  have hp := hm.minus (rounded_eq p)
  have h₁ : (Digits.score pairLayout.W 30 v.num : ℝ) ≤
      (v.den:ℝ) * (eval x F - eval x (tailPoly p)) :=
    by simpa only [map_sub] using! Digits.bound hp pairSound hc hx
  have h₂ : -((Digits.score pairLayout.W 30 v.num : ℝ) * 2^72 + (debit p : ℝ)*v.den)*10^30*2^60 ≤
      (b:ℝ)*l*v.den*2^72 := by exact_mod_cast of_decide_eq_true ht
  have hv : (0:ℝ) < v.den := Nat.cast_pos.mpr hp.1
  (mul_le_mul_iff_right₀ hv).mp
    (by linarith only [h₁,h₂,mul_le_mul_of_nonneg_left (debit_le p hx) hv.le])


theorem fine_sound (ok : validStore g.rows = true) {Y : Config} (ha : admissible Y)
    (hi : InBox (fun i j => (segment g.q i j).prod) Y)
    {i j : Label} (h : i ≠ j) (hp : g.finePair i j = true) : g.PairGood Y i j :=
  let s := (segment g.q i j).dist
  let r := s.toSpan.affine 0
  let d := ‖Y i - Y j‖
  let x : Vector3 := fun _ => s.toSpan.coord d
  have hm := s.mem ha (hi i j h)
  have hX : Cube x := fun _ => s.toSpan.cube hm
  have hr : eval x r = d := s.toSpan.eval_affine rfl
  have ht : eval x (1 - C (1/2 : ℝ) * r^2) = ⟪Y i,Y j⟫ :=
    have hd : d^2 = 2 - 2*⟪Y i,Y j⟫ := chord_sq ha i j
    by rw [map_sub,map_one,map_mul,eval_C,map_pow,hr,hd]; ring
  have he : -((g.led.loss i.val j.val : ℝ) / 10^30 * ((first (tag g.q i j) : ℝ)/2^60)) ≤
      eval x (1 - r * g.forms.pairPoly Zero i j (1-C (1/2 : ℝ)*r^2)-g.penaltyPoly i j) := precise_lower (g.pair_eq ok h) hp hX
  have el : (first (tag g.q i j) : ℝ) / 2^60 = s.lo :=
    (segment_eq _).2.2.2.2.2.2.2.2.2
  have hb : -(g.billed i j * s.lo) ≤ 1 - d * K (g.forms.roots Y) (g.forms.shares Y)
      (g.forms.zonal Y) (extras Zero Y) i j :=
    have hn := g.nonneg i j hX
    have hh := (he.trans_eq (map_sub (eval x) _ _)).trans (sub_le_self _ hn)
    by simpa only [el,map_sub,map_one,map_mul,hr,g.forms.eval_pairPoly Zero ha x i j ht] using! hh
  have hz : 0 ≤ g.billed i j := by unfold billed Ledger.rawLoss; positivity
  have hd : 0 < d := s.positive.trans_le hm.1
  (mul_le_mul_iff_right₀ hd).mp
    (by rw [mul_add,mul_inv_cancel₀ hd.ne']; linarith only [hb,mul_le_mul_of_nonneg_left hm.1 hz])

end T22.Labelled.Seal.Case
