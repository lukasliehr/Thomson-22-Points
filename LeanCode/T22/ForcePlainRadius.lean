import T22.ForcePlainCode

/-! The ordinary pair and the inverse-cube errors reduce to radius
polynomials. The zero identities are checked as signed integers. -/
noncomputable section
namespace T22.ForcePlain
open Two
open ForceCross (R Table)
open Force.Poly

def unit : CAP.Bernstein.Params := ⟨61,1300,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1⟩
def zeroR (a : R) := signedCheck unit 0 0 a.num

theorem zero_sound {a : R} (h : zeroR a = true) (x y z : ℝ) : a.val x y z = 0 := by
  rw [R.val,check_sound (signedCheck_sound h)]
  simp

def invCode (i : Index) (hi : Bool) : R :=
  let r := R.onevar 0
  let x := R.nat 1 - R.divide (r^2) 2
  let q := polyR (inv i) (localR i x)
  if hi then r^3*(q + s56 (err i)) - R.nat 1
  else R.nat 1 - r^3*(q - s56 (err i))

def invReal (i : Index) (hi : Bool) (r : ℝ) :=
  let x := 1-r^2/2
  let q := poly (inv i) (coord i x)
  if hi then r^3*(q + (err i:ℝ)/2^56) - 1
  else 1 - r^3*(q - (err i:ℝ)/2^56)

theorem inv_eq (i : Index) (hi : Bool) (r : ℝ) :
    (invCode i hi).val r 0 0 = invReal i hi r := by
  cases hi <;> simp [invCode,invReal,R.val_div _ _ (by decide : 0 < 2)]

def radialCode (w : Witness) (i : Index) : R :=
  let r := R.onevar 0
  let x := R.nat 1 - R.divide (r^2) 2
  let z := normR x
  R.nat 1 - (R.nat 1 + x)*multR w z -
    r * (R.nat 2 * rootR w x x (R.nat 1) z z + R.nat 2*zonalR w x +
      R.nat 20 * polyR (rad w i) (localR i x))

def radialReal (w : Witness) (i : Index) (r : ℝ) :=
  let x := 1-r^2/2
  1 - (1+x)*multiplier w x - r*(2*root w x x 1 + 2*zonal w x + 20*poly (rad w i) (coord i x))

theorem radial_eq (w : Witness) (i : Index) (r : ℝ) :
    (radialCode w i).val r 0 0 = radialReal w i r := by
  simp only [radialCode, radialReal, R.val_add,R.val_sub,R.val_mul,
    root_val _ _ _ _ (norm_val _ _ _ _) (norm_val _ _ _ _),mult_val _ (norm_val _ _ _ _),
    R.val_div _ _ (by decide : 0 < 2),R.val_pow, R.val_var, R.val_nat,Nat.cast_one,Nat.cast_ofNat,
    zonal_val,poly_val,local_val]
  rfl

def fits (t : Table) (i : Index) : Prop :=
  t.params.off = 0 ∧
  (t.start:ℤ)^2 * 1000 ≤ (2000 - 2*(span i).h)*((2:ℤ)^t.params.s)^2 ∧
  (2000 - 2*(span i).l)*((2:ℤ)^t.params.s)^2 ≤
    (CAP.UniPos.lastCut t.start t.cuts:ℤ)^2 * 1000

instance (t : Table) (i : Index) : Decidable (fits t i) := by unfold fits; infer_instance

theorem interval {i : Index} {x : ℝ} {t : Table} (h : fits t i) (hu : Allowed i x) :
    ((t.start:ℝ)-t.params.off)/2^t.params.s ≤ Real.sqrt (2-2*x) ∧
    Real.sqrt (2-2*x) ≤ ((CAP.UniPos.lastCut t.start t.cuts:ℝ)-t.params.off)/2^t.params.s := by
  have a : (t.start:ℝ)^2 * 1000 ≤ (2000 - 2*((span i).h:ℝ))*((2:ℝ)^t.params.s)^2 := by
    exact_mod_cast h.2.1
  have b : (2000 - 2*((span i).l:ℝ))*((2:ℝ)^t.params.s)^2 ≤
      (CAP.UniPos.lastCut t.start t.cuts:ℝ)^2*1000 := by exact_mod_cast h.2.2
  rw [h.1,Nat.cast_zero,sub_zero,sub_zero]
  exact
    have hp : 0 < ((2:ℝ)^t.params.s)^2 := by positivity
    ⟨Real.le_sqrt_of_sq_le
      (by rw [div_pow,div_le_iff₀ hp]; linarith only [a,mul_le_mul_of_nonneg_right hu.2 hp.le]),
      Real.sqrt_le_iff.mpr ⟨by positivity,
        by rw [div_pow,le_div_iff₀ hp]; linarith only [b,mul_le_mul_of_nonneg_right hu.1 hp.le]⟩⟩

def passed (t : Table) (a : R) :=
  Nat.blt 0 t.denom && CAP.UniPos.checkPoly t.params t.poly t.start t.cuts &&
    zeroR (a - R.divide (R.polynomial t.params t.poly) t.denom)

theorem checked {t : Table} {a : R} {i : Index} {x : ℝ} (hc : fits t i)
    (h : passed t a = true) (hx : Allowed i x) : 0 ≤ a.val (Real.sqrt (2-2*x)) 0 0 := by
  simp only [passed,Bool.and_eq_true,Nat.blt_eq] at h
  exact
    let r := Real.sqrt (2-2*x)
    have hr := interval hc hx
    have he : a.val r 0 0 = CAP.UniPos.pEvalG t.params t.poly r / t.denom := by
      simpa only [R.val_sub,R.val_div _ _ h.1.1,R.polynomial_val,sub_eq_zero] using zero_sound h.2 r 0 0
    (div_nonneg (CAP.UniPos.checkPoly_sound _ _ _ _ h.1.2 r hr.1 hr.2).1
      (Nat.cast_nonneg _)).trans_eq he.symm

end T22.ForcePlain
