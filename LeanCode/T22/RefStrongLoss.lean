import T22.RefStrongPair

noncomputable section
namespace T22.Labelled.Seal.Case
open Factory T22.Labelled.Kronecker Entry MvPolynomial
open scoped RealInnerProductSpace

variable (g : Case)

def pairTest (a : Entry) (b l : ℕ) : Bool :=
  Digits.check pairLayout 30 a &&
    decide (-(Digits.score pairLayout.W 30 a.num) * 10^30 * 2^60 ≤ (b:ℤ)*l*a.den)

def pairPass (i j : Label) : Bool :=
  pairTest (g.pairDifference i j) (g.led.loss i.val j.val) (first (tag g.q i j))

theorem pair_lower {F : Poly} {a : Entry} {b l : ℕ} (hm : Models pairLayout a F)
    (h : pairTest a b l = true) {x : Vector3} (hx : Cube x) :
    -((b:ℝ) / 10^30 * ((l:ℝ)/2^60)) ≤ eval x F :=
  let ⟨hc,ht⟩ := Bool.and_eq_true_iff.mp h
  have h₁ := Digits.bound hm pairSound hc hx
  have h₂ : -(Digits.score pairLayout.W 30 a.num : ℝ) * 10^30 * 2^60 ≤ (b:ℝ)*l*a.den :=
    by exact_mod_cast of_decide_eq_true ht
  (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hm.1 : (0:ℝ)<a.den)).mp
    (by linarith only [h₁,h₂])

def billed (i j : Label) := g.led.rawLoss i j / 10^30

def PairGood (Y : Config) (i j : Label) : Prop :=
  K (g.forms.roots Y) (g.forms.shares Y) (g.forms.zonal Y) (extras Zero Y) i j ≤
    ‖Y i-Y j‖⁻¹ + g.billed i j

theorem pair_sound (ok : validStore g.rows = true) {Y : Config} (ha : admissible Y)
    (hi : InBox (fun i j => (segment g.q i j).prod) Y)
    {i j : Label} (h : i ≠ j) (hp : g.pairPass i j = true) : g.PairGood Y i j :=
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
      eval x (1 - r * g.forms.pairPoly Zero i j (1-C (1/2 : ℝ)*r^2)-g.penaltyPoly i j) := pair_lower (g.pair_eq ok h) hp hX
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
