import T22.RankCensusOne20x0
import T22.RankCensusOne20x260
import T22.RankCensusOne20x520
import T22.RankCensusOne20x780
import T22.RankCensusOne20x1040
import T22.RankCensusOne20x1300
import T22.RankCensusOne20x1560
import T22.RankCensusOne20x1820
import T22.RankCensusOne20x2080
import T22.RankCensusOne20x2340
import T22.RankCensusOne20x2600
import T22.RankCensusOne20x2860
import T22.RankCensusOne20x3120
import T22.RankCensusOne20x3380
import T22.RankCensusOne20x3640
import T22.RankCensusOne20x3900
import T22.RankCensusOne20x4160
import T22.RankCensusOne20x4420
import T22.RankCensusOne20x4680
import T22.RankCensusOne20x4940
import T22.RankCensusOne20x5200
import T22.RankCensusOne20x5460
import T22.RankCensusOne20x5720
import T22.RankCensusOne20x5980
import T22.RankCensusOne20x6240
import T22.RankCensusOne20x6500
import T22.RankCensusOne20x6760
import T22.RankCensusOne20x7020
import T22.RankCensusOne20x7280
import T22.RankCensusOne20x7540
import T22.RankCensusOne20x7800
import T22.RankCensusOne20x8060
import T22.RankCensusOne20x8320
import T22.RankCensusOne20x8580
import T22.RankCensusOne20x8840
import T22.RankCensusOne20x9100
import T22.RankCensusOne20x9360
import T22.RankCensusOne20x9620
import T22.RankCensusOne20x9880
import T22.RankCensusOne20x10140
import T22.RankCensusOne20x10400
import T22.RankCensusOne20x10660
import T22.RankCensusOne20x10920
import T22.RankCensusOne20x11180
import T22.RankCensusOne20x11440
import T22.RankCensusOne20x11700
import T22.RankCensusOne20x11960
noncomputable section
namespace T22.Split.LowRank
open Layers Rank.Labels CAP CAP.Enum
set_option maxRecDepth 54000
set_option maxHeartbeats 60000000
theorem oneChecked20 : Shift.Range one20 one21 20 0 12037 :=
  (Shift.Range.join (Shift.Range.join (Shift.Range.join (Shift.Range.join (Shift.Range.join oneBlock20_0 oneBlock20_260) (Shift.Range.join oneBlock20_520 (Shift.Range.join oneBlock20_780 oneBlock20_1040))) (Shift.Range.join (Shift.Range.join oneBlock20_1300 (Shift.Range.join oneBlock20_1560 oneBlock20_1820)) (Shift.Range.join oneBlock20_2080 (Shift.Range.join oneBlock20_2340 oneBlock20_2600)))) (Shift.Range.join (Shift.Range.join (Shift.Range.join oneBlock20_2860 (Shift.Range.join oneBlock20_3120 oneBlock20_3380)) (Shift.Range.join oneBlock20_3640 (Shift.Range.join oneBlock20_3900 oneBlock20_4160))) (Shift.Range.join (Shift.Range.join oneBlock20_4420 (Shift.Range.join oneBlock20_4680 oneBlock20_4940)) (Shift.Range.join oneBlock20_5200 (Shift.Range.join oneBlock20_5460 oneBlock20_5720))))) (Shift.Range.join (Shift.Range.join (Shift.Range.join (Shift.Range.join oneBlock20_5980 (Shift.Range.join oneBlock20_6240 oneBlock20_6500)) (Shift.Range.join oneBlock20_6760 (Shift.Range.join oneBlock20_7020 oneBlock20_7280))) (Shift.Range.join (Shift.Range.join oneBlock20_7540 (Shift.Range.join oneBlock20_7800 oneBlock20_8060)) (Shift.Range.join oneBlock20_8320 (Shift.Range.join oneBlock20_8580 oneBlock20_8840)))) (Shift.Range.join (Shift.Range.join (Shift.Range.join oneBlock20_9100 (Shift.Range.join oneBlock20_9360 oneBlock20_9620)) (Shift.Range.join oneBlock20_9880 (Shift.Range.join oneBlock20_10140 oneBlock20_10400))) (Shift.Range.join (Shift.Range.join oneBlock20_10660 (Shift.Range.join oneBlock20_10920 oneBlock20_11180)) (Shift.Range.join oneBlock20_11440 (Shift.Range.join oneBlock20_11700 oneBlock20_11960))))))
end T22.Split.LowRank
