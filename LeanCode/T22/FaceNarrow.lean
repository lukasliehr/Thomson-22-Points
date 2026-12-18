import T22.FaceBounds
import T22.FaceData

/-! Exact C02 product gaps and the size of the contact graph. -/
noncomputable section
open scoped RealInnerProductSpace
namespace T22.Face.Narrow

def table : Label → Grid :=
  ![⟨1000000000, 0, 0⟩,
    ⟨-700160506, 139823219, 700160506⟩,
    ⟨700160506, -700160506, 139823219⟩,
    ⟨-1000000000, 0, 0⟩,
    ⟨-700160506, -139823219, -700160506⟩,
    ⟨577350269, -577350269, -577350269⟩,
    ⟨0, 1000000000, 0⟩,
    ⟨0, 0, -1000000000⟩,
    ⟨-577350269, 577350269, -577350269⟩,
    ⟨139823219, 700160506, -700160506⟩,
    ⟨139823219, -700160506, 700160506⟩,
    ⟨0, -1000000000, 0⟩,
    ⟨700160506, -139823219, 700160506⟩,
    ⟨577350269, 577350269, 577350269⟩,
    ⟨-700160506, 700160506, 139823219⟩,
    ⟨700160506, 139823219, -700160506⟩,
    ⟨-700160506, -700160506, -139823219⟩,
    ⟨0, 0, 1000000000⟩,
    ⟨-139823219, -700160506, -700160506⟩,
    ⟨700160506, 700160506, -139823219⟩,
    ⟨-577350269, -577350269, 577350269⟩,
    ⟨-139823219, 700160506, 700160506⟩]

structure Cell (x : V) (p : Grid) : Prop where
  fst : Box 1000000000 1 (1000000000 * x 0) p.x
  snd : Box 1000000000 1 (1000000000 * x 1) p.y
  thd : Box 1000000000 1 (1000000000 * x 2) p.z

theorem negCell {x : ℝ} {p : ℤ} (h : Box 1000000000 1 (1000000000 * x) p) :
    Box 1000000000 1 (1000000000 * -x) (-p) := by simpa only [mul_neg] using h.neg

theorem mkCell {x : ℝ} {p : ℤ} (hp : |(p : ℝ)| ≤ 999999999)
    (lo : (p : ℝ) - 1 ≤ 1000000000 * x) (hi : 1000000000 * x ≤ (p : ℝ) + 1) :
    Box 1000000000 1 (1000000000 * x) p :=
  ⟨abs_le.mpr ⟨by linarith [(abs_le.mp hp).1], by linarith [(abs_le.mp hp).2]⟩,
    hp.trans (by norm_num), abs_le.mpr ⟨by linarith, by linarith⟩⟩

set_option maxHeartbeats 1200000 in
theorem cells {s : ℝ}
    (hs : s ∈ Set.Icc (0.1997016651 : ℝ) (0.1997016652)) (i : Label) :
    Cell (P s i) (table i) :=
  have h₁ := hs.1
  have h₂ := hs.2
  have h₀ : 0 ≤ s := by linarith
  have hu' : 0.700160505 ≤ (Real.sqrt (2+s^2))⁻¹ ∧ (Real.sqrt (2+s^2))⁻¹ ≤ 0.700160507 :=
    scalar (by linarith [sq_nonneg s]) (by norm_num) (by norm_num)
      (by linarith [(sq_le_sq₀ h₀ (by norm_num : (0:ℝ) ≤ 0.1997016652)).mpr h₂])
      (by linarith [(sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 0.1997016651) h₀).mpr h₁])
  have hv' : 0.577350268 ≤ (Real.sqrt 3)⁻¹ ∧ (Real.sqrt 3)⁻¹ ≤ 0.577350270 :=
    scalar (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hw₁ := mul_le_mul h₁ hu'.1 (by norm_num) h₀
  have hw₂ := mul_le_mul h₂ hu'.2 ((show (0:ℝ) ≤ 0.700160505 by norm_num).trans hu'.1) (by norm_num)
  have h0 : Box 1000000000 1 (1000000000 * (0:ℝ)) 0 := by constructor <;> norm_num
  have h1 : Box 1000000000 1 (1000000000 * (1:ℝ)) 1000000000 := by constructor <;> norm_num
  have hu : Box 1000000000 1 (1000000000 * (Real.sqrt (2+s^2))⁻¹) 700160506 :=
    mkCell (by norm_num) (by linarith [hu'.1]) (by linarith [hu'.2])
  have hv : Box 1000000000 1 (1000000000 * (Real.sqrt 3)⁻¹) 577350269 :=
    mkCell (by norm_num) (by linarith [hv'.1]) (by linarith [hv'.2])
  have hw : Box 1000000000 1 (1000000000 * (s * (Real.sqrt (2+s^2))⁻¹)) 139823219 :=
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

def approx (i j : Label) : ℤ :=
  (table i).x * (table j).x + (table i).y * (table j).y + (table i).z * (table j).z

theorem dot_bound {x : Config} (hc : ∀ i, Cell (x i) (table i)) (i j : Label) :
    |10^18 * ⟪x i,x j⟫ - (approx i j : ℝ)| ≤ 6000000000 :=
  have u := hc i
  have v := hc j
  have h := (((u.fst.mul v.fst).add (u.snd.mul v.snd)).add (u.thd.mul v.thd)).err
  by
    rw [inner_xyz, approx]
    convert h using 1 <;> ring_nf

set_option maxHeartbeats 3000000 in
theorem check_adj : ∀ i j : Label, i ≠ j →
    (edge i j = true → 577350006000000000 < approx i j ∧ approx i j < 727749994000000000) ∧
    (edge i j = false → approx i j < 294429994000000000) := by decide +kernel

theorem pair_bounds {x : Config} (hc : ∀ i, Cell (x i) (table i))
    (i j : Label) (hne : i ≠ j) :
    (edge i j = true → 0.57735 < ⟪x i,x j⟫ ∧ ⟪x i,x j⟫ < 0.72775) ∧
    (edge i j = false → ⟪x i,x j⟫ < 0.29443) :=
  have hg := (abs_le.mp (dot_bound hc i j))
  have hn := check_adj i j hne
  ⟨fun e =>
    have h1 : (577350006000000000 : ℝ) < approx i j := by exact_mod_cast (hn.1 e).1
    have h2 : (approx i j : ℝ) < 727749994000000000 := by exact_mod_cast (hn.1 e).2
    ⟨by linarith, by linarith⟩,
   fun e =>
    have h1 : (approx i j : ℝ) < 294429994000000000 := by exact_mod_cast hn.2 e
    by linarith⟩


end T22.Face.Narrow

namespace T22.Face

theorem contact_gap {s : ℝ} (hs : s ∈ Set.Icc s₀ (s₀ + 1 / 10^104)) (i j : Fin 22) (hne : i ≠ j) :
    (edge i j = true → 0.57735 < ⟪P s i,P s j⟫ ∧ ⟪P s i,P s j⟫ < 0.72775) ∧
    (edge i j = false → ⟪P s i,P s j⟫ < 0.29443) :=
  have h : s ∈ Set.Icc (0.1997016651 : ℝ) 0.1997016652 :=
    ⟨le_trans (by norm_num [s₀]) hs.1, le_trans hs.2 (by norm_num [s₀])⟩
  Narrow.pair_bounds (Narrow.cells h) i j hne

open scoped Classical

def thresholdPairs (s : ℝ) : Finset (Finset Label) :=
  (Finset.univ : Finset Label).powerset.filter fun S =>
    ∃ i j, i ≠ j ∧ S = {i,j} ∧ 0.475 ≤ ⟪P s i,P s j⟫

theorem threshold_eq {s : ℝ} (hs : s ∈ Set.Icc (1996 / 10000 : ℝ) (1998 / 10000)) :
    thresholdPairs s = pairFaces :=
  Finset.ext fun S => Iff.intro
    (fun h =>
      have ⟨i,j,hij,e,hij'⟩ := (Finset.mem_filter.mp h).2
      have hadj : edge i j = true := Bool.eq_true_of_not_eq_false
        fun hn => by linarith only [(pair_bounds (cells hs) i j hij).2 hn,hij']
      e.symm ▸ covers_pair i j hadj)
    (fun h =>
      have ⟨p,hp,e⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      have a := good_pairs p hp
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ S),
        p.1,p.2,a.1,e.symm,((edge_iff hs p.1 p.2 a.1).mp a.2).le⟩)

theorem threshold_card {s : ℝ} (hs : s ∈ Set.Icc (1996 / 10000 : ℝ) (1998 / 10000)) :
    (thresholdPairs s).card = 60 :=
  (congrArg Finset.card (threshold_eq hs)).trans count_pairs

end T22.Face
