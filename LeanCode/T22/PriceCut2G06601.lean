import T22.ParamForestLedger
import T22.PriceCut2B0144
import T22.PriceCut2B0148
import T22.PriceCut2B0152
import T22.PriceCut2B0156
import T22.PriceCut2B0160
import T22.PriceCut2B0164
import T22.PriceCut2B0168
import T22.PriceCut2B0172
import T22.PriceCut2B0176
import T22.PriceCut2B0180
import T22.PriceCut2B0184
import T22.PriceCut2B0188
import T22.PriceCut2B0192

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem slicesGraph6601 : Cell.Closed (Census.weak.row 6601) Cell.start :=
  Good.done (cut 11 19 2 (cut 1 2 2 (cut 0 4 2 (cut 19 20 2 (cut 5 15 2 Cut2L0147.proved Cut2L0148.proved) (cut 5 15 2 Cut2L0149.proved Cut2L0150.proved)) (cut 19 20 2 Cut2L0151.proved (cut 0 2 3 Cut2L0152.proved Cut2L0153.proved))) (cut 2 11 2 (cut 10 17 2 (cut 19 20 2 Cut2L0154.proved Cut2L0155.proved) (cut 2 10 2 Cut2L0156.proved Cut2L0157.proved)) (cut 19 20 3 (cut 10 17 2 (cut 0 2 2 Cut2L0158.proved Cut2L0159.proved) (cut 0 4 2 Cut2L0160.proved Cut2L0161.proved)) (cut 15 20 2 (cut 0 4 2 Cut2L0162.proved Cut2L0163.proved) (cut 0 4 2 Cut2L0164.proved Cut2L0165.proved))))) (cut 2 11 2 (cut 10 17 2 (cut 0 4 2 (cut 3 11 3 (cut 1 2 3 Cut2L0166.proved Cut2L0167.proved) (cut 19 20 2 (cut 0 6 4 Cut2L0168.proved Cut2L0169.proved) Cut2L0170.proved)) (cut 4 13 2 (cut 1 2 3 Cut2L0171.proved (cut 0 1 2 Cut2L0172.proved Cut2L0173.proved)) (cut 15 20 3 (cut 19 20 2 Cut2L0174.proved Cut2L0175.proved) (cut 1 2 3 Cut2L0176.proved Cut2L0177.proved)))) (cut 2 10 2 (cut 19 20 2 Cut2L0178.proved Cut2L0179.proved) (cut 0 4 2 Cut2L0180.proved Cut2L0181.proved))) (cut 1 2 2 (cut 0 4 2 (cut 3 11 3 Cut2L0182.proved (cut 19 20 2 Cut2L0183.proved Cut2L0184.proved)) (cut 0 2 2 Cut2L0185.proved Cut2L0186.proved)) (cut 10 17 2 (cut 0 2 3 (cut 0 4 2 Cut2L0187.proved Cut2L0188.proved) (cut 0 4 2 Cut2L0189.proved Cut2L0190.proved)) (cut 19 20 2 (cut 3 11 3 Cut2L0191.proved Cut2L0192.proved) Cut2L0193.proved)))))

theorem slicesG6601 : Window after_deep after_slices 6601 9319 :=
  leaf slicesGraph6601 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.slicesG6601
