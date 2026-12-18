import T22.FaceBase
noncomputable section
open scoped RealInnerProductSpace
namespace T22.Face
theorem scalar {x l h : ℝ} (hx : 0 < x) (hl : 0 < l) (hh : 0 < h)
    (lo : x ≤ l⁻¹ ^ 2) (hi : h⁻¹ ^ 2 ≤ x) :
    l ≤ (Real.sqrt x)⁻¹ ∧ (Real.sqrt x)⁻¹ ≤ h :=
  have hp := Real.sqrt_pos.mpr hx
  ⟨(le_inv_comm₀ hl hp).mpr (Real.sqrt_le_iff.mpr ⟨(inv_pos.mpr hl).le,lo⟩),
    (inv_le_comm₀ hp hh).mpr ((Real.le_sqrt (inv_pos.mpr hh).le hx.le).mpr hi)⟩
set_option maxHeartbeats 1200000 in
theorem cells {s : ℝ}
    (hs : s ∈ Set.Icc (1996 / 10000 : ℝ) (1998 / 10000)) (i : Label) :
    Cell (P s i) (table i) :=
  have h₁ := hs.1
  have h₂ := hs.2
  have h₀ : 0 ≤ s := by linarith
  have hu' : 0.70015 ≤ (Real.sqrt (2+s^2))⁻¹ ∧ (Real.sqrt (2+s^2))⁻¹ ≤ 0.70017 :=
    scalar (by linarith [sq_nonneg s]) (by norm_num) (by norm_num)
      (by linarith [(sq_le_sq₀ h₀ (by norm_num : (0:ℝ) ≤ 1998/10000)).mpr h₂])
      (by linarith [(sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1996/10000) h₀).mpr h₁])
  have hv' : 0.5773 ≤ (Real.sqrt 3)⁻¹ ∧ (Real.sqrt 3)⁻¹ ≤ 0.5775 :=
    scalar (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hw₁ := mul_le_mul h₁ hu'.1 (by norm_num) h₀
  have hw₂ := mul_le_mul h₂ hu'.2 ((show (0:ℝ) ≤ 0.70015 by norm_num).trans hu'.1) (by norm_num)
  have h0 : Box 10000 1 (10000 * (0:ℝ)) 0 := by constructor <;> norm_num
  have h1 : Box 10000 1 (10000 * (1:ℝ)) 10000 := by constructor <;> norm_num
  have hu : Box 10000 1 (10000 * (Real.sqrt (2+s^2))⁻¹) 7002 :=
    mkCell (by norm_num) (by linarith [hu'.1]) (by linarith [hu'.2])
  have hv : Box 10000 1 (10000 * (Real.sqrt 3)⁻¹) 5774 :=
    mkCell (by norm_num) (by linarith [hv'.1]) (by linarith [hv'.2])
  have hw : Box 10000 1 (10000 * (s * (Real.sqrt (2+s^2))⁻¹)) 1398 :=
    mkCell (by norm_num) (by linarith) (by linarith)
  by
    fin_cases i
    · exact ⟨h1, h0, h0⟩
    · exact ⟨negCell hu, hw, hu⟩
    · exact ⟨hu, negCell hu, hw⟩
    · exact ⟨negCell h1, h0, h0⟩
    · exact ⟨negCell hu, negCell hw, negCell hu⟩
    · exact ⟨hv, negCell hv, negCell hv⟩
    · exact ⟨h0, h1, h0⟩
    · exact ⟨h0, h0, negCell h1⟩
    · exact ⟨negCell hv, hv, negCell hv⟩
    · exact ⟨hw, hu, negCell hu⟩
    · exact ⟨hw, negCell hu, hu⟩
    · exact ⟨h0, negCell h1, h0⟩
    · exact ⟨hu, negCell hw, hu⟩
    · exact ⟨hv, hv, hv⟩
    · exact ⟨negCell hu, hu, hw⟩
    · exact ⟨hu, hw, negCell hu⟩
    · exact ⟨negCell hu, negCell hu, negCell hw⟩
    · exact ⟨h0, h0, h1⟩
    · exact ⟨negCell hw, negCell hu, negCell hu⟩
    · exact ⟨hu, hu, negCell hw⟩
    · exact ⟨negCell hv, negCell hv, hv⟩
    · exact ⟨negCell hw, hu, hu⟩

end T22.Face
