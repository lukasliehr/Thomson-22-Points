import T22.TwoFeeCode
noncomputable section
namespace T22.Two.FeeFit
open ForcePlain
set_option maxHeartbeats 50000000
set_option maxRecDepth 30000
set_option Elab.async false

theorem checked435 : Valid (rest w435) ∧ zero w435 = true :=
  ⟨by decide +kernel, by decide +kernel⟩
theorem checked475 : Valid (rest w475) ∧ zero w475 = true :=
  ⟨by decide +kernel, by decide +kernel⟩
theorem checked515 : Valid (rest w515) ∧ zero w515 = true :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem passed (w : Witness) (hw : w ∈ witnesses) :
    Valid (rest w) ∧ zero w = true :=
  cases_w (P := fun a => Valid (rest a) ∧ zero a = true)
    checked435 checked475 checked515 w hw

end T22.Two.FeeFit
