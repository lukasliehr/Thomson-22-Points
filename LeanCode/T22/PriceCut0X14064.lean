import T22.PriceCapStage
import T22.ParamForestLedger
import T22.PriceCut0R0944
import T22.PriceCut0R0959
import T22.PriceCut0R0969
import T22.PriceCut0R0981


namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph14064 : Cap.Closed (Census.weak.row 14064) :=
  Cap.done Cut0L0957.proved

theorem cutsG14064 : Cap.Window after_charts after_cuts 14064 14099 :=
  Cap.leaf cutsGraph14064 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG14064

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph14099 : Cap.Closed (Census.weak.row 14099) :=
  Cap.done Cut0L0959.proved

theorem cutsG14099 : Cap.Window after_charts after_cuts 14099 14101 :=
  Cap.leaf cutsGraph14099 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG14099

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph14101 : Cap.Closed (Census.weak.row 14101) :=
  Cap.done Cut0L0961.proved

theorem cutsG14101 : Cap.Window after_charts after_cuts 14101 14162 :=
  Cap.leaf cutsGraph14101 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG14101

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph14162 : Cap.Closed (Census.weak.row 14162) :=
  Cap.done (Cap.flag 9 15 (Cap.flag 1 5 (Cap.flag 5 13 Cut0L0963.proved Cut0L0964.proved) (Cap.flag 5 13 Cut0L0966.proved (Cap.flag 13 20 Cut0L0968.proved Cut0L0969.proved))) (Cap.flag 3 9 Cut0L0972.proved Cut0L0973.proved))

theorem cutsG14162 : Cap.Window after_charts after_cuts 14162 14187 :=
  Cap.leaf cutsGraph14162 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG14162

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph14187 : Cap.Closed (Census.weak.row 14187) :=
  Cap.done Cut0L0975.proved

theorem cutsG14187 : Cap.Window after_charts after_cuts 14187 14195 :=
  Cap.leaf cutsGraph14187 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG14187

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem cutsGraph14195 : Cap.Closed (Census.weak.row 14195) :=
  Cap.done (Cap.flag 18 21 Cut0L0977.proved (Cap.flag 5 6 (Cap.flag 6 13 Cut0L0980.proved Cut0L0981.proved) (Cap.flag 11 13 (Cap.flag 6 13 Cut0L0983.proved Cut0L0984.proved) (Cap.flag 6 14 Cut0L0986.proved (Cap.flag 3 8 Cut0L0987.proved Cut0L0988.proved)))))

theorem cutsG14195 : Cap.Window after_charts after_cuts 14195 14206 :=
  Cap.leaf cutsGraph14195 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.cutsG14195
