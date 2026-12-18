import T22.ParamForestLedger
import T22.PriceCut0B0260
import T22.PriceCut0B0264
import T22.PriceCut0B0268
import T22.PriceCut0B0272
import T22.PriceCut0B0276

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph4004 : Cell.Closed (Census.weak.row 4004) Cell.start :=
  Good.done (flag 4 5 Cut0L0262.proved (flag 18 21 (flag 12 20 (flag 6 7 Cut0L0263.proved (flag 5 6 Cut0L0264.proved Cut0L0265.proved)) (flag 6 7 Cut0L0266.proved (flag 5 6 Cut0L0267.proved Cut0L0268.proved))) (flag 10 11 (flag 6 7 Cut0L0269.proved (flag 5 13 Cut0L0270.proved (flag 5 6 Cut0L0271.proved Cut0L0272.proved))) (flag 5 6 Cut0L0273.proved (flag 6 7 (flag 1 5 Cut0L0274.proved Cut0L0275.proved) (flag 5 13 Cut0L0276.proved (flag 5 11 Cut0L0277.proved Cut0L0278.proved)))))))

theorem cutsG4004 : Window after_charts after_cuts 4004 4008 :=
  leaf cutsGraph4004 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG4004
