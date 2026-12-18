import T22.LocalRimKernel

/-! Each packed two-by-two weight is positive semidefinite by its
principal minors. A failed minor test contributes the zero polynomial. -/
noncomputable section
namespace T22.Labelled.Seal.Marked
open Moment

def wt (d : ℕ) := (d:ℝ) / 2^88

theorem wt_nn (d : ℕ) : 0 ≤ wt d := by unfold wt; positivity

def Quad.val (B : Quad) (x : ℝ) :=
  if B.b.natAbs^2 ≤ B.a * B.c then
    wt B.a + (((2*B.b:ℤ):ℝ)/2^88 + wt B.c*x)*x
  else 0

theorem Quad.nn (B : Quad) (x : ℝ) : 0 ≤ B.val x := by
  unfold val
  split_ifs with h
  · have hh : (B.b:ℝ)^2 ≤ B.a*B.c := by
      have h' : (B.b.natAbs:ℝ)^2 ≤ B.a*B.c := by exact_mod_cast h
      have e : (B.b.natAbs:ℝ) = |(B.b:ℝ)| := by
        rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
      simpa only [e,sq_abs] using h'
    have h₀ : 0 ≤ (B.a:ℝ) + (2*B.b + B.c*x)*x := by
      by_cases ha : B.a = 0
      · have z : (B.b:ℝ) = 0 := by rw [ha,Nat.cast_zero,zero_mul] at hh; nlinarith
        rw [ha,Nat.cast_zero,z]
        nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) B.c) (sq_nonneg x)]
      · have hpos : (0:ℝ) < B.a := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)
        exact nonneg_of_mul_nonneg_left
          (by nlinarith only [sq_nonneg ((B.a:ℝ)+B.b*x),
            mul_nonneg (sub_nonneg.mpr hh) (sq_nonneg x)]) hpos
    unfold wt
    push_cast
    linarith only [h₀]
  · exact le_rfl

def lossVal (a b : Quad) (x : ℝ) :=
  (1-Theta.north x)*a.val (Theta.north x) + (1+Theta.north x)*b.val (Theta.north x)

theorem loss_nn (a b : Quad) {x : ℝ} (hx : x ∈ Set.Icc (0.475:ℝ) 0.795) :
    0 ≤ lossVal a b x := by
  have h : |Theta.north x| ≤ 1 := by
    norm_num [Theta.north]
    exact abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr (abs_le.mp h).2) (a.nn _))
    (mul_nonneg (by linarith only [(abs_le.mp h).1]) (b.nn _))

def Border.coeff (B : Border) (x : ℝ) :=
  wt B.slope + B.inner.val (Theta.weak x) + wt B.slack*(1-Theta.weak x^2)

theorem Border.coeff_nn (B : Border) {x : ℝ} (hx : x ∈ Set.Icc (0.334978:ℝ) 0.475) :
    0 ≤ B.coeff x := by
  have h : |Theta.weak x| ≤ 1 := by
    norm_num [Theta.weak]
    exact abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  have hx' : Theta.weak x^2 ≤ 1 :=
    by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) h 2
  exact add_nonneg (add_nonneg (wt_nn _) (B.inner.nn _))
    (mul_nonneg (wt_nn _) (sub_nonneg.mpr hx'))

def contactFee (B : Border) (l : Bool) (x : ℝ) :=
  (1/2*(x-0.475)-0.040*l.toNat) * lossVal B.lowA B.highA x +
  (1/2*(x-0.404)-0.111*l.toNat) * lossVal B.lowB B.highB x

namespace Code

variable (v : Vector3)

theorem v_weight (d : ℕ) : (weight d).atV v = wt d := by
  rw [weight,v_pos v _ (by decide : 0 < 2^88),wt,Int.cast_natCast,Nat.cast_pow,Nat.cast_ofNat]

theorem v_posForm (a : Quad) (x : Code) : (pos a x).atV v = a.val (x.atV v) := by
  unfold pos Quad.val
  split_ifs
  · rw [v_add,v_mul,v_add,v_mul,v_weight,v_weight,v_pos v _ (by decide : 0 < 2^88),
      Nat.cast_pow,Nat.cast_ofNat]
  · exact v_zero _

theorem v_strong (x : Code) : (strong x).atV v = Theta.north (x.atV v) := by
  norm_num [strong,Theta.north]; ring
theorem v_inserted (x : Code) : (inserted x).atV v = Theta.weak (x.atV v) := by
  norm_num [inserted,Theta.weak]; ring
theorem v_adjacent (x : Code) : (adjacent x).atV v = Theta.rim (x.atV v) := by
  norm_num [adjacent,Theta.rim]; ring

theorem v_loss (a b : Quad) (x : Code) :
    (quadLoss a b x).atV v = lossVal a b (x.atV v) := by
  simp only [quadLoss,v_add,v_mul,v_sub,v_one,v_posForm,v_strong,lossVal]

theorem v_onContact (B : Border) (l : Bool) (x : Code) :
    (onContact B l x).atV v = contactFee B l (x.atV v) := by
  cases l <;> norm_num [onContact,contactFee,v_loss]

theorem v_P (x y z : Code) :
    (weakP x y z).atV v = Rim.P (x.atV v) (y.atV v) (z.atV v) := by
  norm_num [weakP,Rim.P,Rim.gap]

theorem v_R (x y z : Code) :
    (weakR x y z).atV v = Rim.R (x.atV v) (y.atV v) (z.atV v) := by
  norm_num [weakR,Rim.R,Rim.gap]

end Code
end T22.Labelled.Seal.Marked
