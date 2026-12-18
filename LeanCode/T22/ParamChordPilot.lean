import T22.ParamChordTest

namespace T22.Price.Chart.Nonedge
set_option maxRecDepth 16000
set_option maxHeartbeats 0
set_option Elab.async false

theorem certified4 : Certified 4 := by unfold Certified; decide +kernel
end T22.Price.Chart.Nonedge
