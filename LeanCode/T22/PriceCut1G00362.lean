import T22.ParamForestLedger
import T22.PriceCut1B0000
import T22.PriceCut1B0004
import T22.PriceCut1B0008
import T22.PriceCut1B0012
import T22.PriceCut1B0016
import T22.PriceCut1B0020
import T22.PriceCut1B0024
import T22.PriceCut1B0028
import T22.PriceCut1B0032
import T22.PriceCut1B0036
import T22.PriceCut1B0040
import T22.PriceCut1B0044
import T22.PriceCut1B0048
import T22.PriceCut1B0052
import T22.PriceCut1B0056
import T22.PriceCut1B0060
import T22.PriceCut1B0064
import T22.PriceCut1B0068
import T22.PriceCut1B0072
import T22.PriceCut1B0076

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem deepGraph362 : Cell.Closed (Census.weak.row 362) Cell.start :=
  Good.done (flag 9 15 (flag 11 17 (flag 5 14 (flag 1 5 (flag 14 19 Cut1L0000.proved (flag 0 2 Cut1L0001.proved (flag 18 19 Cut1L0002.proved (flag 4 11 Cut1L0003.proved (flag 12 19 Cut1L0004.proved (flag 2 9 Cut1L0005.proved Cut1L0006.proved)))))) (flag 4 13 (flag 14 19 Cut1L0007.proved Cut1L0008.proved) (flag 18 19 Cut1L0009.proved (flag 0 2 Cut1L0010.proved (flag 14 19 Cut1L0011.proved Cut1L0012.proved))))) (flag 18 19 (flag 1 5 Cut1L0013.proved Cut1L0014.proved) (flag 4 13 (flag 14 19 Cut1L0015.proved Cut1L0016.proved) (flag 14 19 Cut1L0017.proved Cut1L0018.proved)))) (flag 18 19 (flag 5 14 (flag 1 5 (flag 4 11 Cut1L0019.proved Cut1L0020.proved) (flag 4 13 Cut1L0021.proved Cut1L0022.proved)) (flag 4 13 Cut1L0023.proved Cut1L0024.proved)) (flag 4 11 (flag 5 14 (flag 1 5 (flag 14 19 Cut1L0025.proved Cut1L0026.proved) (flag 0 2 Cut1L0027.proved Cut1L0028.proved)) (flag 14 19 Cut1L0029.proved Cut1L0030.proved)) (flag 4 13 (flag 5 14 (flag 1 5 (flag 14 19 Cut1L0031.proved Cut1L0032.proved) (flag 0 2 Cut1L0033.proved Cut1L0034.proved)) (flag 0 2 Cut1L0035.proved (flag 14 19 Cut1L0036.proved Cut1L0037.proved))) (flag 0 2 (flag 5 14 Cut1L0038.proved Cut1L0039.proved) (flag 14 19 Cut1L0040.proved (flag 16 20 Cut1L0041.proved (flag 12 19 Cut1L0042.proved (flag 17 21 Cut1L0043.proved (flag 9 17 Cut1L0044.proved Cut1L0045.proved)))))))))) (flag 18 19 (flag 11 17 (flag 5 14 (flag 1 5 Cut1L0046.proved Cut1L0047.proved) Cut1L0048.proved) (flag 4 13 (flag 5 14 Cut1L0049.proved Cut1L0050.proved) (flag 2 9 Cut1L0051.proved (flag 4 11 Cut1L0052.proved (flag 0 2 Cut1L0053.proved Cut1L0054.proved))))) (flag 4 11 (flag 2 9 (flag 5 14 Cut1L0055.proved Cut1L0056.proved) (flag 12 19 Cut1L0057.proved (flag 14 19 Cut1L0058.proved (flag 9 17 Cut1L0059.proved Cut1L0060.proved)))) (flag 4 13 (flag 11 17 (flag 5 14 (flag 1 5 Cut1L0061.proved Cut1L0062.proved) Cut1L0063.proved) (flag 9 17 Cut1L0064.proved (flag 2 9 Cut1L0065.proved (flag 0 2 Cut1L0066.proved Cut1L0067.proved)))) (flag 11 17 (flag 2 9 Cut1L0068.proved (flag 0 2 Cut1L0069.proved (flag 16 20 Cut1L0070.proved Cut1L0071.proved))) (flag 0 2 Cut1L0072.proved (flag 16 20 (flag 14 19 Cut1L0073.proved Cut1L0074.proved) (flag 2 9 (flag 17 21 Cut1L0075.proved Cut1L0076.proved) (flag 9 17 Cut1L0077.proved Cut1L0078.proved)))))))))

theorem deepG362 : Window after_cuts after_deep 0 1961 :=
  leaf deepGraph362 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.deepG362
