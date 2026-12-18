import T22.ParamForestLedger
import T22.PriceCut1B0176
import T22.PriceCut1B0180

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem deepGraph4027 : Cell.Closed (Census.weak.row 4027) Cell.start :=
  Good.done (flag 10 11 Cut1L0179.proved (flag 16 18 (flag 2 9 Cut1L0180.proved Cut1L0181.proved) Cut1L0182.proved))

theorem deepG4027 : Window after_cuts after_deep 4027 4068 :=
  leaf deepGraph4027 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.deepG4027
