import T22.ParamForestLedger
import T22.PriceCut0L0058
import T22.PriceCut0L0059
import T22.PriceCut0L0060
import T22.PriceCut0L0061
import T22.PriceCut0L0062
import T22.PriceCut0L0063
import T22.PriceCut0L0064

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph331 : Cell.Closed (Census.weak.row 331) Cell.start :=
  Good.done (flag 3 11 (flag 16 19 (flag 14 20 Cut0L0058.proved Cut0L0059.proved) (flag 14 20 Cut0L0060.proved Cut0L0061.proved)) (flag 14 20 Cut0L0062.proved (flag 16 19 Cut0L0063.proved Cut0L0064.proved)))

theorem cutsG331 : Window after_charts after_cuts 331 337 :=
  leaf cutsGraph331 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG331
