import T22.MomentSixPanels
import T22.MomentSixFrame

namespace T22.Moment.QuadCharge

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

theorem all_frames : panels.all (fun p => p.first.valid && p.second.valid) = true := by
  decide +kernel

end T22.Moment.QuadCharge
