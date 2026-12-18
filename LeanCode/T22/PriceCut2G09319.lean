import T22.ParamForestLedger
import T22.PriceCut2B0192
import T22.PriceCut2B0196
import T22.PriceCut2B0200
import T22.PriceCut2B0204

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem slicesGraph9319 : Cell.Closed (Census.weak.row 9319) Cell.start :=
  Good.done (cut 18 21 2 (cut 12 18 2 (cut 2 11 2 (cut 0 5 3 (cut 3 12 2 Cut2L0194.proved Cut2L0195.proved) (cut 9 16 2 Cut2L0196.proved Cut2L0197.proved)) Cut2L0198.proved) (cut 9 17 3 Cut2L0199.proved Cut2L0200.proved)) (cut 2 11 2 (cut 9 16 2 (cut 20 21 4 Cut2L0201.proved Cut2L0202.proved) (cut 2 9 4 Cut2L0203.proved Cut2L0204.proved)) Cut2L0205.proved))

theorem slicesG9319 : Window after_deep after_slices 9319 10156 :=
  leaf slicesGraph9319 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.slicesG9319
