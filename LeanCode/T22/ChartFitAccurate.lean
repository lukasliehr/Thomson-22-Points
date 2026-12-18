import T22.ChartFitReference
import T22.ChartHeight
import T22.ChartSide
import T22.ChartFitA10Link
import T22.ChartFitA10Run
import T22.ChartFitA21Link
import T22.ChartFitA21Run
import T22.ChartFitA22Link
import T22.ChartFitA22Run
import T22.ChartFitH10Link
import T22.ChartFitH10Run
import T22.ChartFitH21Link
import T22.ChartFitH21Run
import T22.ChartFitH22Link
import T22.ChartFitH22Run
import T22.ChartFitA00Link
import T22.ChartFitA00Run
import T22.ChartFitA01Link
import T22.ChartFitA01Run
import T22.ChartFitA02Link
import T22.ChartFitA02Run
import T22.ChartFitH00Link
import T22.ChartFitH00Run
import T22.ChartFitH01Link
import T22.ChartFitH01Run
import T22.ChartFitH02Link
import T22.ChartFitH02Run

/-! Uniform angular and frame-coordinate accuracy on every chart cell. -/
noncomputable section
namespace T22.Price.Chart.Fit
open Lift
namespace Lift

theorem certifiedA10 : AccurateAt true 0 :=
  certify A10.job (inserted false) 0 1 2 (1/4000000) 25700397182 (by decide) (by decide)
    (by decide) A10.tail
    (by change (2:ℝ)^26 * (1/4000000) + ((25700397182:ℕ):ℝ)/2^26 + ((700:ℕ):ℝ) ≤ 1100;norm_num)
    nearA10 A10.safe A10.matched A10.holds

theorem certifiedA21 : AccurateAt true 1 :=
  certify A21.job (inserted true) 0 1 2 (1/4000000) 15640546713 (by decide) (by decide)
    (by decide) A21.tail
    (by change (2:ℝ)^26 * (1/4000000) + ((15640546713:ℕ):ℝ)/2^26 + ((849:ℕ):ℝ) ≤ 1100;norm_num)
    nearA21 A21.safe A21.matched A21.holds

theorem certifiedA22 : AccurateAt true 2 :=
  certify A22.job (inserted true) 0 2 1 (1/4000000) 15640546713 (by decide) (by decide)
    (by decide) A21.tail
    (by change (2:ℝ)^26 * (1/4000000) + ((15640546713:ℕ):ℝ)/2^26 + ((849:ℕ):ℝ) ≤ 1100;norm_num)
    nearA22 A22.safe A22.matched A22.holds

theorem certifiedH10 : AccurateAt true 5 :=
  certify H10.job (up 1) 0 1 2 (5/10^6) 0 (by decide) (by decide)
    (by decide) H10.tail
    (by change (2:ℝ)^26 * (5/10^6) + ((0:ℕ):ℝ)/2^26 + ((474:ℕ):ℝ) ≤ 810;norm_num)
    (nearH10 Height.accurate) H10.safe H10.matched H10.holds

theorem certifiedH21 : AccurateAt true 8 :=
  certify H21.job (up 2) 0 1 2 (5/10^6) 0 (by decide) (by decide)
    (by decide) H21.tail
    (by change (2:ℝ)^26 * (5/10^6) + ((0:ℕ):ℝ)/2^26 + ((474:ℕ):ℝ) ≤ 810;norm_num)
    (nearH21 Height.accurate) H21.safe H21.matched H21.holds

theorem certifiedH22 : AccurateAt true 11 :=
  certify H22.job (up 2) 0 2 1 (5/10^6) 0 (by decide) (by decide)
    (by decide) H21.tail
    (by change (2:ℝ)^26 * (5/10^6) + ((0:ℕ):ℝ)/2^26 + ((474:ℕ):ℝ) ≤ 810;norm_num)
    (nearH22 Height.accurate) H22.safe H22.matched H22.holds

theorem certifiedA00 : AccurateAt false 0 :=
  certify A00.job (mainAngle) 0 1 2 (2/1000000) 24640357403 (by decide) (by decide)
    (by decide) A00.tail
    (by change (2:ℝ)^26 * (2/1000000) + ((24640357403:ℕ):ℝ)/2^26 + ((597:ℕ):ℝ) ≤ 1100;norm_num)
    nearA00 A00.safe A00.matched A00.holds

theorem certifiedA01 : AccurateAt false 1 :=
  certify A01.job (mainAngle) 1 2 0 (2/1000000) 24640357403 (by decide) (by decide)
    (by decide) A00.tail
    (by change (2:ℝ)^26 * (2/1000000) + ((24640357403:ℕ):ℝ)/2^26 + ((597:ℕ):ℝ) ≤ 1100;norm_num)
    nearA01 A01.safe A01.matched A01.holds

theorem certifiedA02 : AccurateAt false 2 :=
  certify A02.job (mainAngle) 2 0 1 (2/1000000) 24640357403 (by decide) (by decide)
    (by decide) A00.tail
    (by change (2:ℝ)^26 * (2/1000000) + ((24640357403:ℕ):ℝ)/2^26 + ((597:ℕ):ℝ) ≤ 1100;norm_num)
    nearA02 A02.safe A02.matched A02.holds

theorem certifiedH00 : AccurateAt false 5 :=
  certify H00.job (up 0) 0 1 2 (5/10^6) 3866958824 (by decide) (by decide)
    (by decide) H00.tail
    (by change (2:ℝ)^26 * (5/10^6) + ((3866958824:ℕ):ℝ)/2^26 + ((416:ℕ):ℝ) ≤ 810;norm_num)
    (nearH00 Height.accurate) H00.safe H00.matched H00.holds

theorem certifiedH01 : AccurateAt false 8 :=
  certify H01.job (up 0) 1 2 0 (5/10^6) 3866958824 (by decide) (by decide)
    (by decide) H00.tail
    (by change (2:ℝ)^26 * (5/10^6) + ((3866958824:ℕ):ℝ)/2^26 + ((416:ℕ):ℝ) ≤ 810;norm_num)
    (nearH01 Height.accurate) H01.safe H01.matched H01.holds

theorem certifiedH02 : AccurateAt false 11 :=
  certify H02.job (up 0) 2 0 1 (5/10^6) 3866958824 (by decide) (by decide)
    (by decide) H00.tail
    (by change (2:ℝ)^26 * (5/10^6) + ((3866958824:ℕ):ℝ)/2^26 + ((416:ℕ):ℝ) ≤ 810;norm_num)
    (nearH02 Height.accurate) H02.safe H02.matched H02.holds

theorem atSide (w : Bool) (r : Fin 12) (hr : 3 ≤ r.val ∧ r.val % 3 ≠ 2) :
    AccurateAt w r := by
  intro i j k hi hj hk x y z hx hy hz
  rw [if_neg (Nat.not_lt.mpr hr.1)]
  exact side_accurate w i j k hi hj hk x y z hx hy hz r hr

theorem all_columns (w : Bool) (r : Fin 12) : AccurateAt w r := by
  cases w <;> fin_cases r
  · exact certifiedA00
  · exact certifiedA01
  · exact certifiedA02
  · exact atSide false 3 (by decide)
  · exact atSide false 4 (by decide)
  · exact certifiedH00
  · exact atSide false 6 (by decide)
  · exact atSide false 7 (by decide)
  · exact certifiedH01
  · exact atSide false 9 (by decide)
  · exact atSide false 10 (by decide)
  · exact certifiedH02
  · exact certifiedA10
  · exact certifiedA21
  · exact certifiedA22
  · exact atSide true 3 (by decide)
  · exact atSide true 4 (by decide)
  · exact certifiedH10
  · exact atSide true 6 (by decide)
  · exact atSide true 7 (by decide)
  · exact certifiedH21
  · exact atSide true 9 (by decide)
  · exact atSide true 10 (by decide)
  · exact certifiedH22

end Lift

theorem accurate : Accurate :=
  fun w i j k hi hj hk u v t hu hv ht r => all_columns w r i j k hi hj hk u v t hu hv ht

#print axioms accurate
end T22.Price.Chart.Fit
