import T22.ParamForestLedger
import T22.PriceCut0L0026
import T22.PriceCut0L0027
import T22.PriceCut0L0028
import T22.PriceCut0L0029
import T22.PriceCut0L0030
import T22.PriceCut0L0031
import T22.PriceCut0L0032
import T22.PriceCut0L0033

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph310 : Cell.Closed (Census.weak.row 310) Cell.start :=
  Good.done (flag 0 1 (flag 3 11 (flag 8 15 (flag 5 15 Cut0L0026.proved (flag 3 4 Cut0L0027.proved Cut0L0028.proved)) (flag 5 15 Cut0L0029.proved Cut0L0030.proved)) (flag 0 5 Cut0L0031.proved Cut0L0032.proved)) Cut0L0033.proved)

theorem cutsG310 : Window after_charts after_cuts 310 311 :=
  leaf cutsGraph310 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG310
