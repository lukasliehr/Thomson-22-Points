import T22.PriceCapStage
import T22.ParamForestLedger
import T22.PriceCut0R0904
import T22.PriceCut0R0915
import T22.PriceCut0R0925
import T22.PriceCut0R0935
import T22.PriceCut0R0944


namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph13740 : Cap.Closed (Census.weak.row 13740) :=
  Cap.done Cut0L0904.proved

theorem cutsG13740 : Cap.Window after_charts after_cuts 13740 13842 :=
  Cap.leaf cutsGraph13740 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG13740

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph13842 : Cap.Closed (Census.weak.row 13842) :=
  Cap.done (Cap.flag 1 8 Cut0L0905.proved (Cap.flag 11 19 (Cap.flag 19 20 Cut0L0907.proved Cut0L0908.proved) (Cap.flag 5 11 Cut0L0910.proved (Cap.flag 16 21 Cut0L0913.proved (Cap.flag 10 11 Cut0L0915.proved (Cap.flag 7 13 Cut0L0916.proved Cut0L0917.proved))))))

theorem cutsG13842 : Cap.Window after_charts after_cuts 13842 13845 :=
  Cap.leaf cutsGraph13842 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG13842

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph13845 : Cap.Closed (Census.weak.row 13845) :=
  Cap.done (Cap.flag 5 11 (Cap.flag 16 20 (Cap.flag 11 19 Cut0L0919.proved (Cap.flag 14 19 Cut0L0921.proved Cut0L0923.proved)) (Cap.flag 11 19 Cut0L0925.proved (Cap.flag 6 14 Cut0L0927.proved (Cap.flag 1 5 Cut0L0929.proved (Cap.flag 12 19 Cut0L0930.proved Cut0L0931.proved))))) (Cap.flag 6 14 (Cap.flag 14 19 Cut0L0933.proved Cut0L0935.proved) (Cap.flag 16 20 (Cap.flag 1 5 Cut0L0937.proved (Cap.flag 19 21 Cut0L0938.proved Cut0L0939.proved)) (Cap.flag 1 5 Cut0L0941.proved (Cap.flag 6 12 Cut0L0943.proved Cut0L0944.proved)))))

theorem cutsG13845 : Cap.Window after_charts after_cuts 13845 14032 :=
  Cap.leaf cutsGraph13845 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG13845

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph14032 : Cap.Closed (Census.weak.row 14032) :=
  Cap.done Cut0L0946.proved

theorem cutsG14032 : Cap.Window after_charts after_cuts 14032 14042 :=
  Cap.leaf cutsGraph14032 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG14032

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph14042 : Cap.Closed (Census.weak.row 14042) :=
  Cap.done (Cap.flag 11 18 Cut0L0948.proved Cut0L0950.proved)

theorem cutsG14042 : Cap.Window after_charts after_cuts 14042 14058 :=
  Cap.leaf cutsGraph14042 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG14042

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph14058 : Cap.Closed (Census.weak.row 14058) :=
  Cap.done Cut0L0952.proved

theorem cutsG14058 : Cap.Window after_charts after_cuts 14058 14064 :=
  Cap.leaf cutsGraph14058 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG14058
