import T22.LocalScalar
import T22.LocalForms

/-! Apply the cubic bound to each unordered pair, including antipodal pairs. -/
noncomputable section
namespace T22.Local
open scoped RealInnerProductSpace
open Finset

theorem radial {x d : V} (hx : ‖x‖ = 1) (hxd : ‖x+d‖ = 1) :
    ⟪x, d⟫ = -‖d‖^2/2 :=
  let h₁ : (1:ℝ)^2 = 1^2 + 2*⟪x,d⟫ + ‖d‖^2 := by
    simpa only [hx, hxd] using norm_add_sq_real x d
  by linarith only [h₁]

private theorem shifted_chord {x y d e : V}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxd : ‖x+d‖ = 1) (hye : ‖y+e‖ = 1) :
    ‖x+d-(y+e)‖^2 = ‖x-y‖^2 - 2*(⟪x,e⟫ + ⟪y,d⟫ + ⟪d,e⟫) := by
  simp only [norm_sub_sq_real, hxd, hye, hx, hy, inner_add_left, inner_add_right,
    real_inner_comm y d]
  ring

private theorem linear_small {x : V} (hx : ‖x‖ = 1) {d : Config}
    (hr : sizeSq d ≤ (29/1000)^2) (i : Fin 22) :
    |⟪x,d i⟫| ≤ 29/1000 :=
  let hd : ‖d i‖^2 ≤ (29/1000:ℝ)^2 :=
    (single_le_sum (s := univ) (f := fun k => ‖d k‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)).trans hr
  calc
    _ ≤ ‖x‖ * ‖d i‖ := abs_real_inner_le_norm _ _
    _ = ‖d i‖ := by rw [hx, one_mul]
    _ ≤ _ := by nlinarith [norm_nonneg (d i)]

def charge (X d : Config) (i j : Fin 22) : ℝ :=
  (‖X i - X j‖⁻¹)^3 * (⟪X j, d i⟫ - ⟪X i, X j⟫ * ⟪X i, d i⟫) -
    8 * ‖d i‖^2 * ‖d j‖^2

set_option maxHeartbeats 800000 in
theorem charged_pair {X d : Config} (hx : admissible X)
    (hz : admissible (X+d)) (hr : sizeSq d ≤ (29/1000)^2)
    (hch : Chords X) {i j : Fin 22} (h : i < j) :
    qpair X d i j + cpair X d i j + (charge X d i j + charge X d j i) ≤
      ‖(X+d) i - (X+d) j‖⁻¹ - ‖X i - X j‖⁻¹ :=
  let hi := radial (x := X i) (d := d i) (hx.2 i) (hz.2 i)
  let hj := radial (x := X j) (d := d j) (hx.2 j) (hz.2 j)
  let hL : |⟪X i,d j⟫ + ⟪X j,d i⟫| ≤ 1/10 :=
    (abs_add_le _ _).trans ((add_le_add (linear_small (hx.2 i) hr j)
      (linear_small (hx.2 j) hr i)).trans (by norm_num))
  let hp := lower_support
      (norm_pos_iff.mpr (sub_ne_zero.mpr (hx.1.ne h.ne)))
      (norm_pos_iff.mpr (sub_ne_zero.mpr (hz.1.ne h.ne)))
      (hch h) hL (shifted_chord (d := d i) (e := d j) (hx.2 i) (hx.2 j) (hz.2 i) (hz.2 j))
  let b := ‖X i-X j‖⁻¹
  let L := ⟪X i,d j⟫ + ⟪X j,d i⟫
  calc
    _ = b^3 * (L + ⟪d i,d j⟫) + 3/2*b^5*L^2 +
          (3*b^5*L*⟪d i,d j⟫ + 5/2*b^7*L^3) - 16*(‖d i‖^2 * ‖d j‖^2) := by
      simp only [qpair, cpair, charge, b, L, hi, hj, real_inner_comm (X i) (X j),
        norm_sub_rev (X j) (X i)]
      ring
    _ ≤ _ := (sub_le_sub_left (mul_le_mul_of_nonneg_left (inner_sq_bound (d i) (d j))
      (show (0:ℝ) ≤ 16 by norm_num)) _).trans hp

end T22.Local
