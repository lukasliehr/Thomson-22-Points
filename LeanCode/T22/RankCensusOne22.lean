import T22.RankCensusOne22x0
import T22.RankCensusOne22x1800
import T22.RankCensusOne22x3600
import T22.RankCensusOne22x5400
import T22.RankCensusOne22x7200
noncomputable section
namespace T22.Split.LowRank
open Layers Rank.Labels CAP CAP.Enum
set_option maxRecDepth 54000
set_option maxHeartbeats 60000000
theorem oneChecked22 : Rejected one22 0 8347 :=
  (Rejected.join (Rejected.join onePaid0 onePaid1800) (Rejected.join onePaid3600 (Rejected.join onePaid5400 onePaid7200)))
end T22.Split.LowRank
