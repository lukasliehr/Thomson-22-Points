import T22.SplitResult
import T22.SplitThirdBank22
noncomputable section
namespace T22.Split
open Layers
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000
theorem rejectThird3264 : Rejected third22 3264 3272 := Rejected.of_tally (by decide +kernel)
theorem rejectThird3272 : Rejected third22 3272 3280 := Rejected.of_tally (by decide +kernel)
theorem rejectThird3280 : Rejected third22 3280 3288 := Rejected.of_tally (by decide +kernel)
theorem rejectThird3288 : Rejected third22 3288 3296 := Rejected.of_tally (by decide +kernel)
theorem rejectThird3296 : Rejected third22 3296 3304 := Rejected.of_tally (by decide +kernel)
theorem rejectThird3304 : Rejected third22 3304 3312 := Rejected.of_tally (by decide +kernel)
theorem rejectThird3312 : Rejected third22 3312 3320 := Rejected.of_tally (by decide +kernel)
theorem rejectThird3320 : Rejected third22 3320 3328 := Rejected.of_tally (by decide +kernel)
theorem rejectThird3328 : Rejected third22 3328 3336 := Rejected.of_tally (by decide +kernel)
theorem rejectThird3336 : Rejected third22 3336 3341 := Rejected.of_tally (by decide +kernel)
theorem rejectThirdPage3264 : Rejected third22 3264 3341 :=
  (Rejected.join (Rejected.join (Rejected.join rejectThird3264 rejectThird3272) (Rejected.join rejectThird3280 (Rejected.join rejectThird3288 rejectThird3296))) (Rejected.join (Rejected.join rejectThird3304 rejectThird3312) (Rejected.join rejectThird3320 (Rejected.join rejectThird3328 rejectThird3336))))
end T22.Split
