import T22.ParamForestLedger
import T22.PriceCut1B0116
import T22.PriceCut1B0120
import T22.PriceCut1B0124
import T22.PriceCut1B0128
import T22.PriceCut1B0132
import T22.PriceCut1B0136
import T22.PriceCut1B0140
import T22.PriceCut1B0144
import T22.PriceCut1B0148
import T22.PriceCut1B0152
import T22.PriceCut1B0156
import T22.PriceCut1B0160
import T22.PriceCut1B0164
import T22.PriceCut1B0168
import T22.PriceCut1B0172
import T22.PriceCut1B0176

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem deepGraph4003 : Cell.Closed (Census.weak.row 4003) Cell.start :=
  Good.done (flag 11 20 (flag 12 13 (flag 0 3 (flag 10 11 (flag 1 7 Cut1L0116.proved Cut1L0117.proved) (flag 9 10 Cut1L0118.proved Cut1L0119.proved)) (flag 9 10 (flag 10 11 Cut1L0120.proved Cut1L0121.proved) (flag 7 14 Cut1L0122.proved (flag 14 21 Cut1L0123.proved (flag 18 21 Cut1L0124.proved Cut1L0125.proved))))) (flag 9 10 (flag 10 11 (flag 0 3 Cut1L0126.proved Cut1L0127.proved) (flag 7 14 Cut1L0128.proved (flag 14 21 Cut1L0129.proved Cut1L0130.proved))) (flag 0 3 (flag 7 14 Cut1L0131.proved (flag 14 21 Cut1L0132.proved Cut1L0133.proved)) (flag 7 14 (flag 18 21 Cut1L0134.proved Cut1L0135.proved) (flag 14 21 Cut1L0136.proved (flag 18 21 Cut1L0137.proved (flag 14 19 Cut1L0138.proved Cut1L0139.proved))))))) (flag 9 10 (flag 7 14 (flag 10 11 Cut1L0140.proved (flag 12 13 Cut1L0141.proved Cut1L0142.proved)) (flag 14 21 (flag 11 19 Cut1L0143.proved (flag 12 13 Cut1L0144.proved Cut1L0145.proved)) (flag 11 19 Cut1L0146.proved (flag 12 13 (flag 4 11 Cut1L0147.proved Cut1L0148.proved) (flag 4 11 Cut1L0149.proved (flag 0 3 Cut1L0150.proved (flag 3 11 Cut1L0151.proved Cut1L0152.proved))))))) (flag 12 13 (flag 0 3 (flag 14 21 Cut1L0153.proved (flag 7 14 Cut1L0154.proved Cut1L0155.proved)) (flag 14 21 (flag 11 19 Cut1L0156.proved Cut1L0157.proved) (flag 7 14 Cut1L0158.proved (flag 4 11 Cut1L0159.proved Cut1L0160.proved)))) (flag 0 3 (flag 7 14 (flag 11 19 Cut1L0161.proved Cut1L0162.proved) (flag 14 21 (flag 11 19 Cut1L0163.proved Cut1L0164.proved) (flag 18 21 Cut1L0165.proved (flag 4 11 Cut1L0166.proved Cut1L0167.proved)))) (flag 14 21 (flag 11 19 Cut1L0168.proved (flag 11 12 Cut1L0169.proved Cut1L0170.proved)) (flag 7 14 (flag 18 21 Cut1L0171.proved (flag 11 19 Cut1L0172.proved Cut1L0173.proved)) (flag 18 21 (flag 11 19 Cut1L0174.proved Cut1L0175.proved) (flag 11 19 Cut1L0176.proved (flag 4 11 Cut1L0177.proved Cut1L0178.proved)))))))))

theorem deepG4003 : Window after_cuts after_deep 4003 4027 :=
  leaf deepGraph4003 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.deepG4003
