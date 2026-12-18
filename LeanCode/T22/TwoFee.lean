import T22.TwoFeeSound
import T22.TwoFeeChecks

/-! A fourth-degree lower bound on the entire marked fee, shared by
the two interpolation bands. The upper error bound is unconditional
on the rest of the trivariate certificate. -/
noncomputable section
namespace T22.Two
open ForcePlain

theorem fee_lower (w : Witness) (hw : w ∈ witnesses) (t : ℝ) (ht : t ∈ Set.Icc (0.435:ℝ) 0.515) :
    ForcePlain.poly (feePoly w) ((1000*t-475)/40) ≤ (∑ m, fee w m t)/10 :=
  sub_nonneg.mp (FeeFit.sound (FeeFit.passed w hw) t ht).1

theorem fee_error (w : Witness) (hw : w ∈ witnesses) (t : ℝ) (ht : t ∈ Set.Icc (0.435:ℝ) 0.515) :
    (∑ m, fee w m t)/10 - ForcePlain.poly (feePoly w) ((1000*t-475)/40) ≤ 1/10^8 :=
  (FeeFit.sound (FeeFit.passed w hw) t ht).2

end T22.Two
