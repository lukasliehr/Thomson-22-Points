import T22.RankCensusOne19x0
import T22.RankCensusOne19x78
import T22.RankCensusOne19x162
import T22.RankCensusOne19x247
import T22.RankCensusOne19x334
import T22.RankCensusOne19x422
import T22.RankCensusOne19x503
import T22.RankCensusOne19x580
import T22.RankCensusOne19x668
import T22.RankCensusOne19x754
import T22.RankCensusOne19x837
import T22.RankCensusOne19x925
import T22.RankCensusOne19x1013
noncomputable section
namespace T22.Split.LowRank
open Layers Rank.Labels CAP CAP.Enum
set_option maxRecDepth 54000
set_option maxHeartbeats 60000000
theorem oneChecked19 : Shift.Range one19 one20 19 0 1090 :=
  (Shift.Range.join (Shift.Range.join (Shift.Range.join oneBlock19_0 (Shift.Range.join oneBlock19_78 oneBlock19_162)) (Shift.Range.join oneBlock19_247 (Shift.Range.join oneBlock19_334 oneBlock19_422))) (Shift.Range.join (Shift.Range.join oneBlock19_503 (Shift.Range.join oneBlock19_580 oneBlock19_668)) (Shift.Range.join (Shift.Range.join oneBlock19_754 oneBlock19_837) (Shift.Range.join oneBlock19_925 oneBlock19_1013))))
end T22.Split.LowRank
