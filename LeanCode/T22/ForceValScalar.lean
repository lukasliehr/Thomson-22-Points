import T22.ForceValData

/-! C07 radial envelopes. The two inverse-cube errors and all three pair
types reduce to univariate chord tests on the common product interval. -/
noncomputable section
namespace T22.ForceVal
open ForceCross (Table R scl encodeCheb encode_val scl_val evalCheb)

def vec (x : R) := R.divide (R.nat 400*x + R.nat 41) 359

@[simp] theorem vec_val (x : R) (u v t : ℝ) :
    (vec x).val u v t = arg (x.val u v t) := by
  simp [vec,arg,R.val_div _ _ (by decide : 0 < 359)]

namespace Data
variable (D : Data)

def left (i : Cl) : Cl := if i = 2 then 1 else 2
def right (i : Cl) : Cl := if i = 2 then 1 else i

def curve (i : Cl) (u : ℝ) :=
  1 - (1+u)*(D.weight (left i) (right i) u + D.weight (right i) (left i) u)/2

def curveCode (i : Cl) (u : R) :=
  R.nat 1 - R.divide ((R.nat 1 + u) *
    (encodeCheb (D.directed (left i) (right i)) (vec u) +
     encodeCheb (D.directed (right i) (left i)) (vec u))) 2

theorem curve_val (i : Cl) (u : R) (x y z : ℝ) :
    (D.curveCode i u).val x y z = D.curve i (u.val x y z) := by
  simp [curveCode,curve,weight,scaled,R.val_div _ _ (by decide : 0 < 2)]

theorem curve_eq (a b : Cl) (h : ¬(a=2 ∧ b=2)) (u : ℝ) :
    D.curve (edge a b) u = 1 - (1+u)*(D.weight a b u + D.weight b a u)/2 := by
  fin_cases a <;> fin_cases b <;>
    simp +decide [curve,weight,directed,add_comm] at h ⊢

def radialCode (k : ℕ) : R :=
  let x := R.onevar 0
  let u := R.nat 1 - R.divide (x^2) 2
  let z := vec u
  if k < 3 then
    let i := Fin.ofNat 3 k
    D.curveCode i u - x*(encodeCheb (D.rad i).num z - scl (D.rad i).eps)
  else if k = 3 then R.nat 1 - x^3 * (encodeCheb D.inv.num z - scl D.inv.eps)
  else x^3 * (encodeCheb D.inv.num z + scl D.inv.eps) - R.nat 1

def radialReal (k : ℕ) (x : ℝ) : ℝ :=
  let u := 1-x^2/2
  if k < 3 then
    let i := Fin.ofNat 3 k
    D.curve i u - x*((D.rad i).approx u - (D.rad i).loss)
  else if k = 3 then 1 - x^3 * (D.inv.approx u - D.inv.loss)
  else x^3 * (D.inv.approx u + D.inv.loss) - 1

theorem radialReal_eq (k : ℕ) (x : ℝ) :
    (D.radialCode k).val x 0 0 = D.radialReal k x := by
  unfold radialReal radialCode
  split_ifs <;>
    simp [R.val_div _ _ (by decide : 0 < 2),curve_val,Curve.approx,Curve.loss,scaled,scl_val]

def arithmetic (t : Table) (k : ℕ) : Bool :=
  Nat.blt 0 t.denom && CAP.UniPos.checkPoly t.params t.poly t.start t.cuts &&
    ((D.radialCode k) - R.divide (R.polynomial t.params t.poly) t.denom).zeroTest

theorem arith_sound {t : Table} {k : ℕ} (h : D.arithmetic t k = true) {x : ℝ}
    (hx : ((t.start:ℝ) - t.params.off) / 2^t.params.s ≤ x)
    (hx' : x ≤ ((CAP.UniPos.lastCut t.start t.cuts:ℝ) - t.params.off) / 2^t.params.s) :
    0 ≤ D.radialReal k x := by
  simp only [arithmetic, Bool.and_eq_true, Nat.blt_eq] at h
  exact
    have e := R.zero_sound h.2 x 0 0
    have he : D.radialReal k x = CAP.UniPos.pEvalG t.params t.poly x / t.denom := by
      simpa only [R.val_sub,radialReal_eq,R.val_div _ _ h.1.1,R.polynomial_val,sub_eq_zero] using e
    (div_nonneg (CAP.UniPos.checkPoly_sound _ _ _ _ h.1.2 x hx hx').1
      (Nat.cast_nonneg _)).trans_eq he.symm

def RadialOK (bits : ℕ → Table) : Prop :=
  ∀ k : Fin 5, (bits k).covers ForceCross.Edge.X ∧ D.arithmetic (bits k) k = true

variable {bits : ℕ → Table}

theorem trial (ht : D.RadialOK bits) {u : ℝ} (hu : u ∈ Set.Icc (-1:ℝ) 0.795) (k : Fin 5) :
    0 ≤ D.radialReal k (Real.sqrt (2-2*u)) :=
  have hu' : ForceCross.inBox ForceCross.Edge.X u := by
    change ((-1000:ℤ):ℝ) ≤ 1000*u ∧ 1000*u ≤ ((795:ℤ):ℝ)
    norm_num
    constructor <;> linarith only [hu.1,hu.2]
  let h := Table.interval (ht k).1 hu'
  D.arith_sound (ht k).2 h.1 h.2

theorem inverse (ht : D.RadialOK bits) (t : ℝ) (hu : t ∈ Set.Icc (-1:ℝ) 0.795) :
    |D.inv.approx t - (Real.sqrt (2-2*t))⁻¹^3| ≤ D.inv.loss :=
  have h₁ := D.trial ht hu 3
  have h₂ := D.trial ht hu 4
  have hpos : 0 < 2-2*t := by linarith only [hu.2]
  have hq : 1-(Real.sqrt (2-2*t))^2/2 = t := by rw [Real.sq_sqrt hpos.le]; ring
  let y := Real.sqrt (2-2*t)
  have hp := pow_pos (Real.sqrt_pos.mpr hpos) 3
  by
    norm_num only [radialReal,show (3:Fin 5).val = 3 by rfl, show (4:Fin 5).val = 4 by rfl,
      hq,if_true,if_false] at h₁ h₂
    have hl := (div_le_iff₀ hp).mpr (by linarith only [h₂] :
      (1:ℝ) ≤ (D.inv.approx t + D.inv.loss) * y^3)
    have he := (le_div_iff₀ hp).mpr (by linarith only [h₁] :
      (D.inv.approx t - D.inv.loss) * y^3 ≤ (1:ℝ))
    rw [inv_pow,← one_div]
    exact abs_le.mpr ⟨by linarith only [hl],by linarith only [he]⟩

theorem radial (ht : D.RadialOK bits) (a b : Cl) (h : ¬(a=2 ∧ b=2))
    (t : ℝ) (hu : t ∈ Set.Icc (-1:ℝ) 0.795) :
    (D.rad (edge a b)).approx t - (D.rad (edge a b)).loss ≤
      (1 - (1+t)*(D.weight a b t + D.weight b a t)/2) * (Real.sqrt (2-2*t))⁻¹ :=
  let i := edge a b
  have hr := D.trial ht hu ⟨i.val,by omega⟩
  have hpos : 0 < 2-2*t := by linarith only [hu.2]
  have hq : 1-(Real.sqrt (2-2*t))^2/2 = t := by rw [Real.sq_sqrt hpos.le]; ring
  by
    simp only [radialReal, if_pos i.isLt, show Fin.ofNat 3 i.val = i by
       ext; simp [Fin.ofNat, Nat.mod_eq_of_lt i.isLt], hq,i,curve_eq D a b h] at hr
    rw [mul_comm]
    exact (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hpos)).mpr (sub_nonneg.mp hr)

end Data

set_option maxRecDepth 6000
set_option maxHeartbeats 0

theorem highRad : high.RadialOK highBits := by
  intro k
  fin_cases k <;> constructor <;> decide +kernel

theorem lowRad : low.RadialOK lowBits := by
  intro k
  fin_cases k <;> constructor <;> decide +kernel

theorem sevenRad : seven.RadialOK sevenBits := by
  intro k
  fin_cases k <;> constructor <;> decide +kernel

end T22.ForceVal
