import T22.ForcePlainLower
import T22.ForcePlainPilot
namespace T22.ForcePlain
open Two
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false
theorem inv_pass (i : Index) :
    (fits (loBits i) i ∧ passed (loBits i) (invCode i false) = true) ∧
    (fits (hiBits i) i ∧ passed (hiBits i) (invCode i true) = true) := by
  fin_cases i <;> refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> decide +kernel

theorem pass435_0 : fits (bits w435 0) 0 ∧ passed (bits w435 0) (radialCode w435 0) = true :=
  ⟨by decide +kernel,rad0⟩

theorem pass435_1 : fits (bits w435 1) 1 ∧ passed (bits w435 1) (radialCode w435 1) = true :=
  ⟨by decide +kernel,by decide +kernel⟩

theorem pass435_2 : fits (bits w435 2) 2 ∧ passed (bits w435 2) (radialCode w435 2) = true :=
  ⟨by decide +kernel,by decide +kernel⟩

theorem pass475_0 : fits (bits w475 0) 0 ∧ passed (bits w475 0) (radialCode w475 0) = true :=
  ⟨by decide +kernel,by decide +kernel⟩

theorem pass475_1 : fits (bits w475 1) 1 ∧ passed (bits w475 1) (radialCode w475 1) = true :=
  ⟨by decide +kernel,by decide +kernel⟩

theorem pass475_2 : fits (bits w475 2) 2 ∧ passed (bits w475 2) (radialCode w475 2) = true :=
  ⟨by decide +kernel,by decide +kernel⟩

theorem pass515_0 : fits (bits w515 0) 0 ∧ passed (bits w515 0) (radialCode w515 0) = true :=
  ⟨by decide +kernel,by decide +kernel⟩

theorem pass515_1 : fits (bits w515 1) 1 ∧ passed (bits w515 1) (radialCode w515 1) = true :=
  ⟨by decide +kernel,by decide +kernel⟩

theorem pass515_2 : fits (bits w515 2) 2 ∧ passed (bits w515 2) (radialCode w515 2) = true :=
  ⟨by decide +kernel,by decide +kernel⟩

theorem rad_pass (w : Witness) (hw : w ∈ witnesses) (i : Index) :
    fits (bits w i) i ∧ passed (bits w i) (radialCode w i) = true :=
  cases_w (P := fun u => fits (bits u i) i ∧ passed (bits u i) (radialCode u i) = true)
    (by fin_cases i
        · exact pass435_0
        · exact pass435_1
        · exact pass435_2)
    (by fin_cases i
        · exact pass475_0
        · exact pass475_1
        · exact pass475_2)
    (by fin_cases i
        · exact pass515_0
        · exact pass515_1
        · exact pass515_2) w hw

theorem fit (w : Witness) (hw : w ∈ witnesses) (i : Index) (t : ℝ) (ht : (span i).contains t) :
    poly (rad w i) (coord i t) ≤ pair w t / 20 ∧
      |poly (inv i) (coord i t) - Two.f t ^ 3| ≤ (err i : ℝ)/2^56 :=
  ⟨lower w (rad_pass w hw) i t ht, inv_bound' inv_pass i t ht⟩

end T22.ForcePlain
#print axioms T22.ForcePlain.fit
