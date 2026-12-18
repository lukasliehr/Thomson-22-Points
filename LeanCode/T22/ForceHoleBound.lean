import T22.ForceHoleScalar
import T22.ForceCrossLocal

/-! The Chebyshev multiplier on pole pairs may lie past the endpoint 1.
Its upper bound is proved by the two-term difference recurrence. -/
noncomputable section
namespace T22.ForceHole
open Finset CAP.Wsos
open ForceCross (evalCheb scaled)

theorem cheb_monotone {x y : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) :
    ∀ j : ℕ, 1 ≤ tV x j ∧ tV x j ≤ tV y j ∧
      0 ≤ tV x (j+1)-tV x j ∧ tV x (j+1)-tV x j ≤ tV y (j+1)-tV y j
  | 0 => by simp only [tV]; exact ⟨le_rfl,le_rfl,sub_nonneg.mpr hx,by linarith only [hy]⟩
  | j+1 =>
    let ⟨a,b,c,d⟩ := cheb_monotone hx hy j
    have a' : 1 ≤ tV x (j+1) := by linarith only [a,c]
    have b' : tV x (j+1) ≤ tV y (j+1) := by linarith only [b,d]
    have g : 0 ≤ (x-1)*tV x (j+1) := mul_nonneg (sub_nonneg.mpr hx) (by linarith)
    have h : (x-1)*tV x (j+1) ≤ (y-1)*tV y (j+1) :=
      mul_le_mul (by linarith only [hy]) b' (by linarith) (by linarith)
    ⟨a',b',by rw [show tV x (j+2) = 2*x*tV x (j+1)-tV x j from rfl]; linarith only [g,c],
      by rw [show tV x (j+2) = 2*x*tV x (j+1)-tV x j from rfl, show tV y (j+2) = 2*y*tV y (j+1)-tV y j from rfl]; linarith only [h,d]⟩

theorem cheb_majorant {x y : ℝ} (hl : -1 ≤ x) (hr : x ≤ y) (hy : 1 ≤ y) (j : ℕ) :
    |tV x j| ≤ tV y j :=
  (le_total x 1).elim
    (fun h => (abs_tV_le (abs_le.mpr ⟨hl,h⟩) j).trans (cheb_monotone hy le_rfl j).1)
    (fun h =>
      let hh := cheb_monotone h hr j
      (abs_of_nonneg (zero_le_one.trans hh.1)).trans_le hh.2.1)

theorem multiplier {f : Bool} {x : ℝ} (h : (if f then pp else rr).contains x) :
    |evalCheb (coeff f) (vector x)| ≤ bound f :=
  have hr : -1 ≤ vector x ∧ vector x ≤ (if f then upper else 1) := by
    cases f <;> norm_num [pp,rr,ForceBern.Span.contains,vector,upper] at h ⊢ <;>
      constructor <;> linarith [h.1,h.2]
  have hh : 1 ≤ (if f then upper else 1) := by cases f <;> norm_num [upper]
  (Finset.abs_sum_le_sum_abs
    (fun j => scaled ((coeff f).getD j 0) * tV (vector x) j)
    (range (coeff f).length)).trans
    (sum_le_sum fun j _ => (abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left (cheb_majorant hr.1 hr.2 hh j) (abs_nonneg _)))

theorem protects {x y z d : ℝ} {f : Bool} (hx : (if f then pp else rr).contains x)
    (h : |z-x*y| ≤ 1) (he : |fApprox y - d| ≤ scaled errInv) :
    evalCheb (coeff f) (vector x) * ((z-x*y) * d) ≤ penalty f x y z :=
  have hm := multiplier (f := f) hx
  have hz := abs_sub_comm d (fApprox y)
  have h₀ := ForceCross.scalar_product h hm (hz.trans_le he)
  by unfold penalty; unfold fApprox at h₀; linarith only [h₀]

end T22.ForceHole
