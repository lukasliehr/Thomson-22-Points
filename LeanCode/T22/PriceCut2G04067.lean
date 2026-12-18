import T22.ParamForestLedger
import T22.PriceCut2B0000
import T22.PriceCut2B0004
import T22.PriceCut2B0008
import T22.PriceCut2B0012
import T22.PriceCut2B0016
import T22.PriceCut2B0020
import T22.PriceCut2B0024
import T22.PriceCut2B0028
import T22.PriceCut2B0032
import T22.PriceCut2B0036
import T22.PriceCut2B0040
import T22.PriceCut2B0044
import T22.PriceCut2B0048
import T22.PriceCut2B0052
import T22.PriceCut2B0056
import T22.PriceCut2B0060
import T22.PriceCut2B0064

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem slicesGraph4067 : Cell.Closed (Census.weak.row 4067) Cell.start :=
  Good.done (cut 2 9 2 (cut 4 13 2 (cut 13 14 2 (cut 4 11 3 (cut 8 9 2 Cut2L0000.proved Cut2L0001.proved) (cut 8 9 2 (cut 10 11 2 Cut2L0002.proved (cut 11 18 2 Cut2L0003.proved Cut2L0004.proved)) (cut 10 11 2 Cut2L0005.proved Cut2L0006.proved))) (cut 14 21 3 (cut 8 9 2 Cut2L0007.proved Cut2L0008.proved) (cut 8 9 2 (cut 7 14 2 Cut2L0009.proved Cut2L0010.proved) (cut 7 14 3 Cut2L0011.proved Cut2L0012.proved)))) (cut 4 11 2 (cut 9 18 2 (cut 8 9 4 (cut 10 11 3 Cut2L0013.proved (cut 13 14 2 Cut2L0014.proved Cut2L0015.proved)) (cut 1 2 2 (cut 1 6 4 Cut2L0016.proved Cut2L0017.proved) Cut2L0018.proved)) (cut 8 9 2 (cut 7 14 3 Cut2L0019.proved Cut2L0020.proved) (cut 1 6 3 Cut2L0021.proved Cut2L0022.proved))) (cut 10 11 2 (cut 8 9 2 (cut 13 14 2 Cut2L0023.proved Cut2L0024.proved) (cut 7 8 2 Cut2L0025.proved Cut2L0026.proved)) (cut 8 9 2 (cut 7 14 3 Cut2L0027.proved (cut 13 14 2 Cut2L0028.proved Cut2L0029.proved)) (cut 13 14 2 (cut 0 4 3 Cut2L0030.proved Cut2L0031.proved) Cut2L0032.proved))))) (cut 13 14 2 (cut 4 11 2 (cut 8 9 2 (cut 9 18 2 (cut 4 13 4 (cut 7 15 2 Cut2L0033.proved Cut2L0034.proved) (cut 7 15 2 Cut2L0035.proved Cut2L0036.proved)) (cut 4 13 4 Cut2L0037.proved Cut2L0038.proved)) (cut 4 13 4 (cut 7 15 3 Cut2L0039.proved Cut2L0040.proved) (cut 7 15 3 Cut2L0041.proved Cut2L0042.proved))) (cut 4 13 2 (cut 8 9 2 (cut 10 11 2 Cut2L0043.proved (cut 14 21 4 Cut2L0044.proved Cut2L0045.proved)) (cut 14 21 3 Cut2L0046.proved Cut2L0047.proved)) (cut 8 9 2 (cut 9 18 2 (cut 7 14 4 Cut2L0048.proved Cut2L0049.proved) Cut2L0050.proved) (cut 10 11 3 Cut2L0051.proved (cut 14 21 4 Cut2L0052.proved Cut2L0053.proved))))) (cut 14 21 3 (cut 8 9 2 (cut 4 13 2 Cut2L0054.proved Cut2L0055.proved) (cut 18 21 2 Cut2L0056.proved Cut2L0057.proved)) (cut 4 11 3 (cut 4 13 2 (cut 7 14 2 Cut2L0058.proved Cut2L0059.proved) (cut 7 14 2 Cut2L0060.proved Cut2L0061.proved)) (cut 8 9 2 (cut 7 14 3 Cut2L0062.proved Cut2L0063.proved) Cut2L0064.proved)))))

theorem slicesG4067 : Window after_deep after_slices 0 5001 :=
  leaf slicesGraph4067 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.slicesG4067
