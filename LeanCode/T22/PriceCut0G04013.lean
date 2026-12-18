import T22.ParamForestLedger
import T22.PriceCut0B0280
import T22.PriceCut0B0284
import T22.PriceCut0B0288
import T22.PriceCut0B0292
import T22.PriceCut0B0296
import T22.PriceCut0B0300
import T22.PriceCut0B0304

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph4013 : Cell.Closed (Census.weak.row 4013) Cell.start :=
  Good.done (flag 13 14 (flag 4 5 (flag 15 21 Cut0L0281.proved Cut0L0282.proved) (flag 6 7 (flag 15 21 Cut0L0283.proved Cut0L0284.proved) (flag 5 13 Cut0L0285.proved Cut0L0286.proved))) (flag 15 21 (flag 4 5 (flag 6 7 Cut0L0287.proved Cut0L0288.proved) (flag 13 20 Cut0L0289.proved (flag 5 13 Cut0L0290.proved Cut0L0291.proved))) (flag 4 5 (flag 6 7 (flag 13 20 Cut0L0292.proved Cut0L0293.proved) (flag 10 18 Cut0L0294.proved (flag 5 13 Cut0L0295.proved (flag 8 15 Cut0L0296.proved Cut0L0297.proved)))) (flag 5 13 (flag 10 11 Cut0L0298.proved (flag 10 18 Cut0L0299.proved (flag 8 15 Cut0L0300.proved Cut0L0301.proved))) (flag 10 18 Cut0L0302.proved (flag 8 15 Cut0L0303.proved (flag 13 20 Cut0L0304.proved Cut0L0305.proved)))))))

theorem cutsG4013 : Window after_charts after_cuts 4013 4141 :=
  leaf cutsGraph4013 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG4013
