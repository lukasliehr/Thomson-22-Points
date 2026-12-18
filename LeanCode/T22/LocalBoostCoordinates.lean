import T22.LocalBoostArithmetic
import T22.LocalBoostForm
import T22.FaceCells

/-! Coordinate enclosures at scale 2^48 obtained from the parameter bracket. -/
noncomputable section
namespace T22.Boost
open CAP.Interval

def Inside (X : Config) : Prop :=
  (∀ i : Label, ∀ k : Fin 3, E (xyz i k) (X i k)) ∧ ∀ i, ‖X i‖ = 1

private theorem cell (n : ℕ) (x : ℝ)
    (h : |x * 2^48 - ((n:ℝ) - 4611686018427387904)| ≤ 1) :
    E (n, 1, true) x :=
  FEnc.of_enc (by simpa only [Enc, bias, Nat.cast_one, Nat.cast_ofNat] using h)

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000 in
theorem inside {s : ℝ} (hlo : s₀ < s) (hhi : s < s₀ + 1/10^104)
    (ha : admissible (P s)) : Inside (P s) :=
  have h₁ : 0.199701665176688896 ≤ s :=
    le_trans (by norm_num [s₀]) hlo.le
  have h₂ : s ≤ 0.199701665176688897 :=
    hhi.le.trans (by norm_num [s₀])
  have h₀ : 0 ≤ s := (by norm_num : (0:ℝ) ≤ 0.199701665176688896).trans h₁
  have hu : 0.70016050569232902 ≤ (Real.sqrt (2+s^2))⁻¹ ∧
      (Real.sqrt (2+s^2))⁻¹ ≤ 0.70016050569232903 :=
    Face.scalar (by positivity) (by norm_num) (by norm_num)
      (by linarith only [pow_le_pow_left₀ h₀ h₂ 2])
      (by linarith only [pow_le_pow_left₀ (by norm_num) h₁ 2])
  have hv : 0.57735026918962576 ≤ (Real.sqrt 3)⁻¹ ∧ (Real.sqrt 3)⁻¹ ≤ 0.57735026918962577 :=
    Face.scalar (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hw₁ := mul_le_mul h₁ hu.1 (by norm_num) h₀
  have hw₂ := mul_le_mul h₂ hu.2 ((show (0:ℝ) ≤ 0.70016050569232902 by norm_num).trans hu.1)
    (by norm_num)
  have pos0 := cell 4611686018427387904 (0) (by
    simp only [Nat.cast_ofNat]
    exact abs_le.mpr ⟨by linarith only [],by linarith only []⟩)
  have pos1 := cell 4611967493404098560 (1) (by
    simp only [Nat.cast_ofNat]
    exact abs_le.mpr ⟨by linarith only [],by linarith only []⟩)
  have neg1 := cell 4611404543450677248 (-(1)) (by
    simp only [Nat.cast_ofNat]
    exact abs_le.mpr ⟨by linarith only [],by linarith only []⟩)
  have posv := cell 4611848528080961945 ((Real.sqrt 3)⁻¹) (by
    simp only [Nat.cast_ofNat]
    exact abs_le.mpr ⟨by linarith only [hv.1,hv.2],by linarith only [hv.1,hv.2]⟩)
  have negv := cell 4611523508773813863 (-((Real.sqrt 3)⁻¹)) (by
    simp only [Nat.cast_ofNat]
    exact abs_le.mpr ⟨by linarith only [hv.1,hv.2],by linarith only [hv.1,hv.2]⟩)
  have posu := cell 4611883096089421373 ((Real.sqrt (2+s^2))⁻¹) (by
    simp only [Nat.cast_ofNat]
    exact abs_le.mpr ⟨by linarith only [hu.1,hu.2],by linarith only [hu.1,hu.2]⟩)
  have negu := cell 4611488940765354435 (-((Real.sqrt (2+s^2))⁻¹)) (by
    simp only [Nat.cast_ofNat]
    exact abs_le.mpr ⟨by linarith only [hu.1,hu.2],by linarith only [hu.1,hu.2]⟩)
  have posw := cell 4611725375164665117 ((s*(Real.sqrt (2+s^2))⁻¹)) (by
    simp only [Nat.cast_ofNat]
    exact abs_le.mpr ⟨by linarith only [hw₁,hw₂],by linarith only [hw₁,hw₂]⟩)
  have negw := cell 4611646661690110691 (-((s*(Real.sqrt (2+s^2))⁻¹))) (by
    simp only [Nat.cast_ofNat]
    exact abs_le.mpr ⟨by linarith only [hw₁,hw₂],by linarith only [hw₁,hw₂]⟩)
  have hx : ∀ i : Label, ∀ k : Fin 3, E (xyz i k) (P s i k) := fun i k => by
    fin_cases i <;> fin_cases k
    · exact pos1
    · exact pos0
    · exact pos0
    · exact negu
    · exact posw
    · exact posu
    · exact posu
    · exact negu
    · exact posw
    · exact neg1
    · exact pos0
    · exact pos0
    · exact negu
    · exact negw
    · exact negu
    · exact posv
    · exact negv
    · exact negv
    · exact pos0
    · exact pos1
    · exact pos0
    · exact pos0
    · exact pos0
    · exact neg1
    · exact negv
    · exact posv
    · exact negv
    · exact posw
    · exact posu
    · exact negu
    · exact posw
    · exact negu
    · exact posu
    · exact pos0
    · exact neg1
    · exact pos0
    · exact posu
    · exact negw
    · exact posu
    · exact posv
    · exact posv
    · exact posv
    · exact negu
    · exact posu
    · exact posw
    · exact posu
    · exact posw
    · exact negu
    · exact negu
    · exact negu
    · exact negw
    · exact pos0
    · exact pos0
    · exact pos1
    · exact negw
    · exact negu
    · exact negu
    · exact posu
    · exact posu
    · exact negw
    · exact negv
    · exact negv
    · exact posv
    · exact negw
    · exact posu
    · exact posu
  ⟨hx,ha.2⟩

end T22.Boost
