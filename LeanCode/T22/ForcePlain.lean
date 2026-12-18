import T22.ForcePlainFit
import T22.ForcePlainAll435
import T22.ForcePlainAll475
import T22.ForcePlainAll515

/-! The 30 distinct sorted charts imply the ordinary inequality for
each of the three endpoint witnesses, without an assumption on the
ordering of the products or their separation from chart boundaries. -/
namespace T22.ForcePlain
open Two

theorem allCases (w : Witness) (hw : w ∈ witnesses) (i j k : Index) :
    Valid w i j k :=
  (cases_w (P := fun a => a ∈ witnesses → Valid a i j k)
    (fun h => all435 h i j k) (fun h => all475 h i j k) (fun h => all515 h i j k) w hw) hw

theorem ordinary (w : Witness) (hw : w ∈ witnesses) (x y z : ℝ)
    (hx : x ∈ Set.Icc (-1:ℝ) 0.795) (hy : y ∈ Set.Icc (-1:ℝ) 0.795)
    (hz : z ∈ Set.Icc (-1:ℝ) 0.795) (hd : 0 ≤ ForceBern.det x y z) :
    0 ≤ Two.slack w x y z :=
  let ⟨i,a⟩ := covers x hx
  let ⟨j,b⟩ := covers y hy
  let ⟨k,c⟩ := covers z hz
  transfer hw (fit w hw) (allCases w hw i j k) a b c hd

end T22.ForcePlain
#print axioms T22.ForcePlain.ordinary
