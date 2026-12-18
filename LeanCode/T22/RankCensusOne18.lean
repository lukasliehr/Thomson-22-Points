import T22.RankCensusOne18x0
import T22.RankCensusOne18x56
noncomputable section
namespace T22.Split.LowRank
open Layers Rank.Labels CAP CAP.Enum
set_option maxRecDepth 54000
set_option maxHeartbeats 60000000
theorem oneChecked18 : Shift.Range one18 one19 18 0 105 :=
  (Shift.Range.join oneBlock18_0 oneBlock18_56)
end T22.Split.LowRank
