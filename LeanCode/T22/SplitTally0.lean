import T22.SplitResult
import T22.SplitThirdBank22
noncomputable section
namespace T22.Split
open Layers
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000
theorem rejectThird0 : Rejected third22 0 8 := Rejected.of_tally (by decide +kernel)
theorem rejectThird8 : Rejected third22 8 16 := Rejected.of_tally (by decide +kernel)
theorem rejectThird16 : Rejected third22 16 24 := Rejected.of_tally (by decide +kernel)
theorem rejectThird24 : Rejected third22 24 32 := Rejected.of_tally (by decide +kernel)
theorem rejectThird32 : Rejected third22 32 40 := Rejected.of_tally (by decide +kernel)
theorem rejectThird40 : Rejected third22 40 48 := Rejected.of_tally (by decide +kernel)
theorem rejectThird48 : Rejected third22 48 56 := Rejected.of_tally (by decide +kernel)
theorem rejectThird56 : Rejected third22 56 64 := Rejected.of_tally (by decide +kernel)
theorem rejectThirdPage0 : Rejected third22 0 64 :=
  (Rejected.join (Rejected.join (Rejected.join rejectThird0 rejectThird8) (Rejected.join rejectThird16 rejectThird24)) (Rejected.join (Rejected.join rejectThird32 rejectThird40) (Rejected.join rejectThird48 rejectThird56)))
end T22.Split
