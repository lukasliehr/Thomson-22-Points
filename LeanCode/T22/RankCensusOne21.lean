import T22.RankCensusOne21x0
import T22.RankCensusOne21x285
import T22.RankCensusOne21x570
import T22.RankCensusOne21x855
import T22.RankCensusOne21x1140
import T22.RankCensusOne21x1425
import T22.RankCensusOne21x1665
import T22.RankCensusOne21x1950
import T22.RankCensusOne21x2235
import T22.RankCensusOne21x2520
import T22.RankCensusOne21x2805
import T22.RankCensusOne21x3090
import T22.RankCensusOne21x3370
import T22.RankCensusOne21x3655
import T22.RankCensusOne21x3932
import T22.RankCensusOne21x4217
import T22.RankCensusOne21x4502
import T22.RankCensusOne21x4664
import T22.RankCensusOne21x4949
import T22.RankCensusOne21x5234
import T22.RankCensusOne21x5450
import T22.RankCensusOne21x5735
import T22.RankCensusOne21x6020
import T22.RankCensusOne21x6305
import T22.RankCensusOne21x6584
import T22.RankCensusOne21x6869
import T22.RankCensusOne21x7154
import T22.RankCensusOne21x7439
import T22.RankCensusOne21x7724
import T22.RankCensusOne21x8009
import T22.RankCensusOne21x8294
import T22.RankCensusOne21x8579
import T22.RankCensusOne21x8864
import T22.RankCensusOne21x9149
import T22.RankCensusOne21x9434
import T22.RankCensusOne21x9719
import T22.RankCensusOne21x10004
import T22.RankCensusOne21x10289
noncomputable section
namespace T22.Split.LowRank
open Layers Rank.Labels CAP CAP.Enum
set_option maxRecDepth 54000
set_option maxHeartbeats 60000000
theorem oneChecked21 : Shift.Range one21 one22 21 0 10342 :=
  (Shift.Range.join (Shift.Range.join (Shift.Range.join (Shift.Range.join (Shift.Range.join oneBlock21_0 oneBlock21_285) (Shift.Range.join oneBlock21_570 oneBlock21_855)) (Shift.Range.join (Shift.Range.join oneBlock21_1140 oneBlock21_1425) (Shift.Range.join oneBlock21_1665 (Shift.Range.join oneBlock21_1950 oneBlock21_2235)))) (Shift.Range.join (Shift.Range.join (Shift.Range.join oneBlock21_2520 oneBlock21_2805) (Shift.Range.join oneBlock21_3090 (Shift.Range.join oneBlock21_3370 oneBlock21_3655))) (Shift.Range.join (Shift.Range.join oneBlock21_3932 oneBlock21_4217) (Shift.Range.join oneBlock21_4502 (Shift.Range.join oneBlock21_4664 oneBlock21_4949))))) (Shift.Range.join (Shift.Range.join (Shift.Range.join (Shift.Range.join oneBlock21_5234 oneBlock21_5450) (Shift.Range.join oneBlock21_5735 oneBlock21_6020)) (Shift.Range.join (Shift.Range.join oneBlock21_6305 oneBlock21_6584) (Shift.Range.join oneBlock21_6869 (Shift.Range.join oneBlock21_7154 oneBlock21_7439)))) (Shift.Range.join (Shift.Range.join (Shift.Range.join oneBlock21_7724 oneBlock21_8009) (Shift.Range.join oneBlock21_8294 (Shift.Range.join oneBlock21_8579 oneBlock21_8864))) (Shift.Range.join (Shift.Range.join oneBlock21_9149 oneBlock21_9434) (Shift.Range.join oneBlock21_9719 (Shift.Range.join oneBlock21_10004 oneBlock21_10289))))))
end T22.Split.LowRank
