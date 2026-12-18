import T22.ParamForestLedger
import T22.PriceCut1B0076
import T22.PriceCut1B0080
import T22.PriceCut1B0084
import T22.PriceCut1B0088
import T22.PriceCut1B0092
import T22.PriceCut1B0096
import T22.PriceCut1B0100
import T22.PriceCut1B0104
import T22.PriceCut1B0108
import T22.PriceCut1B0112

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem deepGraph1961 : Cell.Closed (Census.weak.row 1961) Cell.start :=
  Good.done (flag 2 10 (flag 4 11 (flag 16 18 Cut1L0079.proved Cut1L0080.proved) (flag 11 18 Cut1L0081.proved (flag 4 13 Cut1L0082.proved Cut1L0083.proved))) (flag 9 10 (flag 16 18 (flag 4 11 Cut1L0084.proved Cut1L0085.proved) (flag 11 18 Cut1L0086.proved (flag 15 16 Cut1L0087.proved Cut1L0088.proved))) (flag 11 18 (flag 4 11 (flag 16 18 Cut1L0089.proved Cut1L0090.proved) (flag 16 18 Cut1L0091.proved Cut1L0092.proved)) (flag 3 10 (flag 4 11 Cut1L0093.proved Cut1L0094.proved) (flag 10 17 (flag 16 18 Cut1L0095.proved Cut1L0096.proved) (flag 4 13 Cut1L0097.proved (flag 1 9 Cut1L0098.proved (flag 1 2 Cut1L0099.proved (flag 15 16 Cut1L0100.proved (flag 7 14 Cut1L0101.proved (flag 7 15 Cut1L0102.proved (flag 5 14 Cut1L0103.proved (flag 5 13 Cut1L0104.proved (flag 4 5 Cut1L0105.proved (flag 12 20 Cut1L0106.proved (flag 20 21 Cut1L0107.proved (flag 0 3 Cut1L0108.proved (flag 7 16 Cut1L0109.proved (flag 4 11 (flag 1 5 (flag 8 17 Cut1L0110.proved (flag 16 18 (flag 19 21 Cut1L0111.proved Cut1L0112.proved) Cut1L0113.proved)) Cut1L0114.proved) Cut1L0115.proved)))))))))))))))))))

theorem deepG1961 : Window after_cuts after_deep 1961 4003 :=
  leaf deepGraph1961 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.deepG1961
