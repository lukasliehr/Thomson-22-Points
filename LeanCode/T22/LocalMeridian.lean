import Mathlib.Analysis.Calculus.Deriv.Prod
import T22.Stationary

/-! Tangent velocity at the representative of the twelve-point orbit. -/
noncomputable section
namespace T22.Local
open scoped RealInnerProductSpace
open Finset

theorem deriv_map {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {v : E} (h : HasDerivAt g v 0) (T : E →L[ℝ] V) :
    HasDerivAt (fun t => T (g t)) (T v) 0 :=
  ((hasDerivAt_const (0:ℝ) T).clm_apply h).congr_deriv (by simp)

private theorem deriv_coords {g : ℝ → V} {v : V}
    (h : ∀ k : Fin 3, HasDerivAt (fun t => g t k) (v k) 0) :
    HasDerivAt g v 0 :=
  let f : ℝ → Fin 3 → ℝ := fun t => (g t).ofLp
  let T := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap
  deriv_map (g := f) (v := v.ofLp) (hasDerivAt_pi.mpr h) T

def speed (s : ℝ) (v : V) : ℝ := (v 1 - s*v 2) * Real.sqrt (2+s^2)
def line (s : ℝ) (v : V) (t : ℝ) : ℝ := s + t * speed s v

theorem line_zero (s : ℝ) (v : V) : line s v 0 = s := by simp [line]

theorem deriv_line (s : ℝ) (v : V) : HasDerivAt (line s v) (speed s v) 0 :=
  (((hasDerivAt_id' (0:ℝ)).mul_const (speed s v)).const_add s).congr_deriv (one_mul _)

private theorem radial_tangent {s : ℝ} {v : V}
    (hv : -v 2 = v 0) (ht : ⟪P s 1,v⟫ = 0) : 2*v 2+s*v 1=0 :=
  let u := (Real.sqrt (2+s^2))⁻¹
  have he : ⟪(!₂[-u,s*u,u] : V),v⟫ = 0 := ht
  have h : (-u)*v 0 + s*u*v 1 + u*v 2 = 0 := by
    simpa [PiLp.inner_apply, Fin.sum_univ_three, mul_comm] using he
  have hn : u ≠ 0 := by dsimp [u]; positivity
  mul_left_cancel₀ hn (by rw [← hv] at h; linarith only [h])

private theorem deriv_denominator {s : ℝ} {v : V} (ht : 2*v 2+s*v 1=0) :
    HasDerivAt (fun t => Real.sqrt (2 + line s v t ^ 2)) (-(2+s^2)*v 2) 0 :=
  have h0 : 0 < 2 + line s v 0 ^ 2 := by positivity
  have h1 : 0 < Real.sqrt (2+s^2) := by positivity
  have he : ((↑(2:ℕ):ℝ) * line s v 0 ^ (2-1:ℕ) * speed s v) /
      (2*Real.sqrt (2 + line s v 0 ^ 2)) = -(2+s^2)*v 2 := by
    rw [line_zero, div_eq_iff (by positivity)]
    norm_num [speed]
    linear_combination (2 * Real.sqrt (2 + s^2)) * ht
  ((((deriv_line s v).pow 2).const_add (2:ℝ)).sqrt h0.ne').congr_deriv he

theorem velocity_repr {s : ℝ} {v : V}
    (hv : -v 2 = v 0) (ht : ⟪P s 1,v⟫ = 0) :
    HasDerivAt (fun t => P (line s v t) 1) v 0 :=
  let g := line s v
  let u := fun t => (Real.sqrt (2+g t^2))⁻¹
  have hg : g 0 = s := line_zero _ _
  have hp : 0 < 2+s^2 := by positivity
  have hz : 0 < Real.sqrt (2+s^2) := Real.sqrt_pos.mpr hp
  have hden := deriv_denominator (radial_tangent hv ht)
  have hu : HasDerivAt u (v 2) 0 :=
    (hden.fun_inv (by positivity)).congr_deriv (by
      rw [line_zero, Real.sq_sqrt hp.le, div_eq_iff hp.ne']
      ring)
  have hw : HasDerivAt (fun t => g t * u t) (v 1) 0 :=
    ((deriv_line s v).mul hu).congr_deriv (by
      simp only [line_zero, u, hg, speed, mul_assoc, mul_inv_cancel₀ hz.ne', mul_one,
        sub_add_cancel])
  have hx : HasDerivAt (fun t => -u t) (v 0) 0 := hu.neg.congr_deriv hv
  deriv_coords fun k => by fin_cases k <;> [exact hx; exact hw; exact hu]

end T22.Local
