import T22.ForceHoleCode

/-! Univariate checks on ordinary pairs and error transfer to the exact Coulomb potential. -/
noncomputable section
namespace T22.ForceHole
open ForceCross (Table R scaled scl evalCheb encodeCheb encode_val scl_val)
open Code (vec vec_val)
open Finset CAP.Wsos

def rho (x : ℝ) := evalCheb radial (vector x) - scaled errRad
def fApprox (x : ℝ) := evalCheb inverse (vector x)
def price (x : ℝ) := 1 - (1+x) * evalCheb S (vector x)

def radialCode (k : ℕ) : R :=
  let x := R.onevar 0
  let u := R.nat 1 - R.divide (x^2) 2
  let z := vec u
  match k with
  | 0 => R.nat 1 - (R.nat 1 + u)*encodeCheb S z - x*(encodeCheb radial z - scl errRad)
  | 1 => R.nat 1 - x^3 * (encodeCheb inverse z - scl errInv)
  | _ => x^3 * (encodeCheb inverse z + scl errInv) - R.nat 1

def radialReal (k : ℕ) (x : ℝ) : ℝ :=
  let u := 1-x^2/2
  match k with
  | 0 => price u - x*rho u
  | 1 => 1 - x^3 * (fApprox u - scaled errInv)
  | _ => x^3 * (fApprox u + scaled errInv) - 1

theorem radialReal_eq (k : ℕ) (x : ℝ) : (radialCode k).val x 0 0 = radialReal k x := by
  rcases k with _|(_|k) <;>
    simp [radialCode,radialReal, R.val_div _ _ (by decide : 0 < 2),
      price, fApprox, rho, scl_val]

def arithmetic (t : Table) (k : ℕ) : Bool :=
  Nat.blt 0 t.denom && CAP.UniPos.checkPoly t.params t.poly t.start t.cuts &&
    ((radialCode k) - R.divide (R.polynomial t.params t.poly) t.denom).zeroTest

theorem arith_sound {t : Table} {k : ℕ} (h : arithmetic t k = true) {x : ℝ}
    (hx : ((t.start:ℝ) - t.params.off) / 2^t.params.s ≤ x)
    (hx' : x ≤ ((CAP.UniPos.lastCut t.start t.cuts:ℝ) - t.params.off) / 2^t.params.s) :
    0 ≤ radialReal k x := by
  simp only [arithmetic, Bool.and_eq_true, Nat.blt_eq] at h
  exact
    have e := R.zero_sound h.2 x 0 0
    have he : radialReal k x = CAP.UniPos.pEvalG t.params t.poly x / t.denom := by
      simpa only [R.val_sub,radialReal_eq,R.val_div _ _ h.1.1,R.polynomial_val,sub_eq_zero] using e
    (div_nonneg (CAP.UniPos.checkPoly_sound _ _ _ _ h.1.2 x hx hx').1
      (Nat.cast_nonneg _)).trans_eq he.symm

theorem covers (k : Fin 3) : (bits k).covers ForceCross.Edge.X := by
  fin_cases k <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 6000 in
theorem checked (k : Fin 3) : arithmetic (bits k) k = true := by
  fin_cases k <;> decide +kernel

theorem trial {u : ℝ} (hu : rr.contains u) (k : Fin 3) :
    0 ≤ radialReal k (Real.sqrt (2-2*u)) :=
  let h := Table.interval (covers k) hu
  arith_sound (checked k) h.1 h.2

theorem gain {Y : Config} (hy : admissible Y) {i j : Force.Label} (hij : i ≠ j)
    (hb : rr.contains (Force.gram Y i j)) :
    rho (Force.gram Y i j) ≤ ‖Y i - Y j‖⁻¹ * price (Force.gram Y i j) := by
  have h := trial hb 0
  have hq : Real.sqrt (2-2*Force.gram Y i j) = ‖Y i-Y j‖ :=
    by rw [Force.gram_chord hy,
      show 2-2*(1-‖Y i-Y j‖^2/2) = ‖Y i-Y j‖^2 by ring,Real.sqrt_sq (norm_nonneg _)]
  simp only [Fin.val_zero,hq,radialReal,← Force.gram_chord hy i j] at h
  exact (le_inv_mul_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (hy.1.ne hij)))).mpr
    (sub_nonneg.mp h)

theorem error {Y : Config} (hy : admissible Y) {i j : Force.Label} (hij : i ≠ j)
    (hb : rr.contains (Force.gram Y i j)) :
    |fApprox (Force.gram Y i j) - ‖Y i - Y j‖⁻¹^3| ≤ scaled errInv := by
  have h₁ := trial hb 1
  have h₂ := trial hb 2
  have hq : Real.sqrt (2-2*Force.gram Y i j) = ‖Y i-Y j‖ :=
    by rw [Force.gram_chord hy,
      show 2-2*(1-‖Y i-Y j‖^2/2) = ‖Y i-Y j‖^2 by ring,Real.sqrt_sq (norm_nonneg _)]
  simp only [show (1:Fin 3).val = 1 by rfl,show (2:Fin 3).val = 2 by rfl,hq,radialReal,
    ← Force.gram_chord hy i j] at h₁ h₂
  exact
    have hp := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hy.1.ne hij))) 3
    have hl := (div_le_iff₀ hp).mpr (by linarith only [h₂] :
      (1:ℝ) ≤ (fApprox (Force.gram Y i j) + scaled errInv) * ‖Y i - Y j‖^3)
    have he := (le_div_iff₀ hp).mpr (by linarith only [h₁] :
      (fApprox (Force.gram Y i j) - scaled errInv) * ‖Y i - Y j‖^3 ≤ (1:ℝ))
    by rw [inv_pow,← one_div]; exact abs_le.mpr ⟨by linarith,by linarith⟩

end T22.ForceHole
