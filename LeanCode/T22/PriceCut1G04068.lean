import T22.ParamForestLedger
import T22.PriceCut1B0180
import T22.PriceCut1B0184
import T22.PriceCut1B0188
import T22.PriceCut1B0192
import T22.PriceCut1B0196
import T22.PriceCut1B0200
import T22.PriceCut1B0204
import T22.PriceCut1B0208
import T22.PriceCut1B0212
import T22.PriceCut1B0216
import T22.PriceCut1B0220
import T22.PriceCut1B0224
import T22.PriceCut1B0228

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem deepGraph4068 : Cell.Closed (Census.weak.row 4068) Cell.start :=
  Good.done (flag 17 21 (flag 2 10 (flag 4 13 Cut1L0183.proved Cut1L0184.proved) (flag 11 18 Cut1L0185.proved Cut1L0186.proved)) (flag 11 18 (flag 14 21 (flag 2 10 (flag 4 13 (flag 8 17 Cut1L0187.proved Cut1L0188.proved) (flag 1 5 Cut1L0189.proved Cut1L0190.proved)) (flag 15 17 Cut1L0191.proved (flag 10 17 Cut1L0192.proved Cut1L0193.proved))) (flag 7 14 Cut1L0194.proved (flag 1 2 Cut1L0195.proved (flag 1 5 Cut1L0196.proved Cut1L0197.proved)))) (flag 10 17 (flag 2 10 (flag 14 21 (flag 4 13 (flag 1 5 Cut1L0198.proved (flag 7 14 Cut1L0199.proved (flag 1 2 Cut1L0200.proved (flag 1 7 Cut1L0201.proved Cut1L0202.proved)))) (flag 1 5 Cut1L0203.proved (flag 7 8 Cut1L0204.proved (flag 15 17 Cut1L0205.proved (flag 7 14 Cut1L0206.proved Cut1L0207.proved))))) (flag 1 5 Cut1L0208.proved (flag 7 14 Cut1L0209.proved (flag 7 8 Cut1L0210.proved (flag 15 17 Cut1L0211.proved Cut1L0212.proved))))) (flag 1 2 (flag 14 21 (flag 4 13 Cut1L0213.proved Cut1L0214.proved) Cut1L0215.proved) (flag 15 17 (flag 1 5 Cut1L0216.proved Cut1L0217.proved) (flag 1 5 Cut1L0218.proved (flag 7 8 (flag 4 13 Cut1L0219.proved Cut1L0220.proved) (flag 7 15 Cut1L0221.proved Cut1L0222.proved)))))) (flag 15 17 (flag 7 8 Cut1L0223.proved (flag 1 5 Cut1L0224.proved Cut1L0225.proved)) (flag 1 5 Cut1L0226.proved (flag 7 8 (flag 1 2 Cut1L0227.proved Cut1L0228.proved) (flag 7 15 Cut1L0229.proved (flag 1 2 Cut1L0230.proved Cut1L0231.proved))))))))

theorem deepG4068 : Window after_cuts after_deep 4068 6484 :=
  leaf deepGraph4068 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.deepG4068
