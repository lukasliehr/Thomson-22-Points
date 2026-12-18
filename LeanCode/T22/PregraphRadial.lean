import T22.PregraphData
import T22.ForceCrossSigned

/-! The ordinary and contact chord intervals carry different Chebyshev
coordinates. A single E3 verifier serves all four counting tests. -/
noncomputable section
namespace T22.Pregraph
open ForceCross (R Table cheb cheb_val)
open Finset CAP.Wsos

def lit (k : ℤ) := R.divide (R.int k) (2^49)
def poly (l : List ℤ) (x : R) := R.sum (fun j => lit (l.getD j 0) * cheb x j) l.length

@[simp] theorem lit_val (k : ℤ) (u v t : ℝ) : (lit k).val u v t = scale k := by
  rw [lit,R.val_div _ _ (show 0 < (2^49:ℕ) by decide),R.val_int,Nat.cast_pow,Nat.cast_ofNat,scale]

@[simp] theorem poly_val (l : List ℤ) (x : R) (u v t : ℝ) :
    (poly l x).val u v t = series l (x.val u v t) := by
  simp only [poly, series,R.val_sum,R.val_mul,lit_val,cheb_val]

def codeArg (e : Bool) (x : R) :=
  let a := box e
  R.nat 2 * R.divide (R.nat 1000*x - R.int a.l) (ForceBern.width a).toNat - R.nat 1

theorem width (e : Bool) : 0 < ForceBern.width (box e) := by cases e <;> decide

@[simp] theorem coord_val (e : Bool) (x : R) (u v t : ℝ) :
    (codeArg e x).val u v t = Side.normArg ⟨e,x.val u v t⟩ := by
  have hm : (((ForceBern.width (box e)).toNat:ℕ):ℝ) = (ForceBern.width (box e):ℝ) :=
    by exact_mod_cast Int.toNat_of_nonneg (width e).le
  have ha : 0 < (ForceBern.width (box e)).toNat := by have := width e; omega
  simp only [codeArg,Side.normArg,ForceBern.Span.coord,R.val_sub,R.val_mul,R.val_int,
    R.val_nat,R.val_div _ _ ha,hm,Nat.cast_ofNat,Nat.cast_one]

namespace Data
variable (D : Data)

def radialCode (e : Bool) (k : ℕ) : R :=
  let x := R.onevar 0
  let z := R.nat 1 - R.divide (x^2) 2
  let v := codeArg e z
  match k with
  | 0 => R.nat 1 + (R.nat 1 + z)*poly (D.st e) v -
    x * (poly (D.rad e).num v - lit (D.rad e).eps)
  | 1 => R.nat 1 - x^3*(poly (D.inv e).num v - lit (D.inv e).eps)
  | _ => x^3*(poly (D.inv e).num v + lit (D.inv e).eps) - R.nat 1

def radialReal (e : Bool) (k : ℕ) (x : ℝ) : ℝ :=
  let u : Side := ⟨e,1-x^2/2⟩
  match k with
  | 0 => 1 + (1+u.t)*D.weight u - x*((D.rad e).approx u - (D.rad e).loss)
  | 1 => 1 - x^3*((D.inv e).approx u - (D.inv e).loss)
  | _ => x^3*((D.inv e).approx u + (D.inv e).loss) - 1

theorem radial_eq (e : Bool) (k : ℕ) (x : ℝ) :
    (D.radialCode e k).val x 0 0 = D.radialReal e k x := by
  rcases k with _|(_|k) <;>
    simp [radialCode,radialReal,R.val_div _ _ (by decide : 0 < 2),weight,
      Curve.approx,Curve.loss]

def ok (t : Table) (e : Bool) (k : ℕ) : Bool :=
  Nat.blt 0 t.denom && CAP.UniPos.checkPoly t.params t.poly t.start t.cuts &&
    ((D.radialCode e k) - R.divide (R.polynomial t.params t.poly) t.denom).zeroTest

theorem ok_sound {t : Table} {e : Bool} {k : ℕ} (h : D.ok t e k = true) {x : ℝ}
    (hx : ((t.start:ℝ) - t.params.off) / 2^t.params.s ≤ x)
    (hx' : x ≤ ((CAP.UniPos.lastCut t.start t.cuts:ℝ) - t.params.off) / 2^t.params.s) :
    0 ≤ D.radialReal e k x := by
  simp only [ok,Bool.and_eq_true,Nat.blt_eq] at h
  exact
    have hf := R.zero_sound h.2 x 0 0
    have he : D.radialReal e k x = CAP.UniPos.pEvalG t.params t.poly x / t.denom := by
      simpa only [R.val_sub,radial_eq,R.val_div _ _ h.1.1,R.polynomial_val,sub_eq_zero] using hf
    (div_nonneg (CAP.UniPos.checkPoly_sound _ _ _ _ h.1.2 x hx hx').1
      (Nat.cast_nonneg _)).trans_eq he.symm

def covers (t : Table) (e : Bool) : Prop :=
  t.params.off = 0 ∧
  (t.start:ℤ)^2 * 1000 ≤ (2000 - 2*(box e).h)*((2:ℤ)^t.params.s)^2 ∧
  (2000 - 2*(box e).l)*((2:ℤ)^t.params.s)^2 ≤
    (CAP.UniPos.lastCut t.start t.cuts:ℤ)^2 * 1000

instance (t : Table) (e : Bool) : Decidable (covers t e) := by unfold covers; infer_instance

theorem interval {x : Side} {t : Table} (h : covers t x.e) (hu : x.allowed) :
    ((t.start:ℝ)-t.params.off)/2^t.params.s ≤ Real.sqrt (2-2*x.t) ∧
    Real.sqrt (2-2*x.t) ≤ ((CAP.UniPos.lastCut t.start t.cuts:ℝ)-t.params.off)/2^t.params.s := by
  have a : (t.start:ℝ)^2 * 1000 ≤ (2000 - 2*((box x.e).h:ℝ))*((2:ℝ)^t.params.s)^2 := by
    exact_mod_cast h.2.1
  have b : (2000 - 2*((box x.e).l:ℝ))*((2:ℝ)^t.params.s)^2 ≤
      (CAP.UniPos.lastCut t.start t.cuts:ℝ)^2*1000 := by exact_mod_cast h.2.2
  rw [h.1,Nat.cast_zero,sub_zero,sub_zero]
  exact
    have hp : 0 < ((2:ℝ)^t.params.s)^2 := by positivity
    ⟨Real.le_sqrt_of_sq_le
      (by rw [div_pow,div_le_iff₀ hp]; linarith only [a,mul_le_mul_of_nonneg_right hu.2 hp.le]),
      Real.sqrt_le_iff.mpr ⟨by positivity,
        by rw [div_pow,le_div_iff₀ hp]; linarith only [b,mul_le_mul_of_nonneg_right hu.1 hp.le]⟩⟩

theorem prepare (t : Bool → ℕ → Table) (hm : D.mass = (D.row.squareSum:ℝ)/2^98)
    (hc : ∀ e, ∀ i : Fin 3, covers (t e i) e ∧ D.ok (t e i) e i = true) :
    D.Prepared :=
  have values {x : Side} (hx : x.allowed) (k : Fin 3) :
      0 ≤ D.radialReal x.e k (Real.sqrt (2-2*x.t)) :=
    let h := interval (hc x.e k).1 hx
    D.ok_sound (hc x.e k).2 h.1 h.2
  have pos {x : Side} (hx : x.allowed) : 0 < 2-2*x.t :=
    have ht : (box x.e).h < 1000 := by cases x.e <;> decide
    by linarith only [hx.2, show ((box x.e).h:ℝ) < 1000 by exact_mod_cast ht]
  have exact_x {x : Side} (hx : x.allowed) :
      (⟨x.e,1-(Real.sqrt (2-2*x.t))^2/2⟩ : Side) = x := by
    rw [Real.sq_sqrt (pos hx).le, show 1-(2-2*x.t)/2 = x.t by ring]
  ⟨hm,fun {x} hx =>
    have h := values hx 0
    by
      simp only [Fin.val_zero,radialReal, exact_x hx] at h
      rw [show 1-(Real.sqrt (2-2*x.t))^2/2 = x.t by rw [Real.sq_sqrt (pos hx).le]; ring] at h
      rw [mul_comm]
      exact (le_inv_mul_iff₀ (Real.sqrt_pos.mpr (pos hx))).mpr (sub_nonneg.mp h),
    fun {x} hx =>
      have h₁ := values hx 1
      have h₂ := values hx 2
      have hp := pow_pos (Real.sqrt_pos.mpr (pos hx)) 3
      by
        simp only [show (1:Fin 3).val = 1 by rfl,show (2:Fin 3).val = 2 by rfl,
          radialReal, exact_x hx] at h₁ h₂
        have hl := (div_le_iff₀ hp).mpr (by linarith only [h₂] :
          (1:ℝ) ≤ ((D.inv x.e).approx x + (D.inv x.e).loss) * (Real.sqrt (2-2*x.t))^3)
        have he := (le_div_iff₀ hp).mpr (by linarith only [h₁] :
          ((D.inv x.e).approx x - (D.inv x.e).loss) * (Real.sqrt (2-2*x.t))^3 ≤ (1:ℝ))
        rw [inv_pow,← one_div]
        exact abs_le.mpr ⟨by linarith only [hl],by linarith only [he]⟩⟩

end Data
end T22.Pregraph
