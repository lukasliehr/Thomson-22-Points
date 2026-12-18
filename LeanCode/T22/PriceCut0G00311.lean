import T22.ParamForestLedger
import T22.PriceCut0L0034
import T22.PriceCut0L0035
import T22.PriceCut0L0036
import T22.PriceCut0L0037
import T22.PriceCut0L0038
import T22.PriceCut0L0039
import T22.PriceCut0L0040
import T22.PriceCut0L0041
import T22.PriceCut0L0042
import T22.PriceCut0L0043
import T22.PriceCut0L0044
import T22.PriceCut0L0045
import T22.PriceCut0L0046
import T22.PriceCut0L0047
import T22.PriceCut0L0048
import T22.PriceCut0L0049
import T22.PriceCut0L0050
import T22.PriceCut0L0051
import T22.PriceCut0L0052
import T22.PriceCut0L0053
import T22.PriceCut0L0054
import T22.PriceCut0L0055
import T22.PriceCut0L0056
import T22.PriceCut0L0057

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph311 : Cell.Closed (Census.weak.row 311) Cell.start :=
  Good.done (flag 8 16 (flag 1 8 (flag 13 15 Cut0L0034.proved Cut0L0035.proved) (flag 9 11 (flag 13 15 (flag 5 13 (flag 2 3 Cut0L0036.proved Cut0L0037.proved) (flag 12 20 Cut0L0038.proved (flag 1 6 Cut0L0039.proved (flag 5 6 Cut0L0040.proved Cut0L0041.proved)))) (flag 12 20 Cut0L0042.proved (flag 1 6 Cut0L0043.proved (flag 19 21 Cut0L0044.proved (flag 18 21 Cut0L0045.proved Cut0L0046.proved))))) (flag 12 20 Cut0L0047.proved (flag 1 6 Cut0L0048.proved (flag 19 21 Cut0L0049.proved (flag 2 9 Cut0L0050.proved Cut0L0051.proved)))))) (flag 9 11 (flag 1 8 Cut0L0052.proved (flag 12 20 Cut0L0053.proved Cut0L0054.proved)) (flag 12 20 Cut0L0055.proved (flag 1 8 Cut0L0056.proved Cut0L0057.proved))))

theorem cutsG311 : Window after_charts after_cuts 311 331 :=
  leaf cutsGraph311 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG311
