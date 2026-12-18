import T22.PriceCapStage
import T22.ParamForestLedger
import T22.PriceCut1R1455
import T22.PriceCut1R1465
import T22.PriceCut1R1475
import T22.PriceCut1R1487
import T22.PriceCut1R1497
import T22.PriceCut1R1509
import T22.PriceCut1R1518
import T22.PriceCut1R1526
import T22.PriceCut1R1534


namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem deepGraph15615 : Cap.Closed (Census.weak.row 15615) :=
  Cap.done (Cap.flag 13 19 (Cap.flag 8 16 (Cap.flag 16 18 (Cap.flag 3 11 Cut1L1460.proved Cut1L1462.proved) (Cap.flag 2 9 Cut1L1465.proved (Cap.flag 9 11 Cut1L1467.proved (Cap.flag 9 18 Cut1L1469.proved Cut1L1470.proved)))) (Cap.flag 6 15 Cut1L1471.proved (Cap.flag 2 9 Cut1L1473.proved (Cap.flag 9 11 Cut1L1475.proved (Cap.flag 9 18 Cut1L1476.proved Cut1L1477.proved))))) (Cap.flag 2 9 (Cap.flag 5 13 Cut1L1478.proved (Cap.flag 6 15 Cut1L1482.proved (Cap.flag 3 11 (Cap.flag 0 6 Cut1L1484.proved Cut1L1487.proved) Cut1L1489.proved))) (Cap.flag 0 6 (Cap.flag 5 13 (Cap.flag 8 16 (Cap.flag 9 11 Cut1L1491.proved (Cap.flag 9 18 Cut1L1492.proved Cut1L1493.proved)) (Cap.flag 8 9 Cut1L1496.proved (Cap.flag 16 18 Cut1L1497.proved Cut1L1500.proved))) (Cap.flag 8 16 (Cap.flag 2 3 (Cap.flag 16 18 Cut1L1502.proved Cut1L1504.proved) (Cap.flag 16 18 (Cap.flag 9 11 Cut1L1506.proved (Cap.flag 9 18 Cut1L1508.proved Cut1L1509.proved)) (Cap.flag 6 15 Cut1L1512.proved (Cap.flag 9 11 Cut1L1513.proved (Cap.flag 9 18 Cut1L1514.proved Cut1L1515.proved))))) (Cap.flag 8 9 Cut1L1516.proved (Cap.flag 9 18 Cut1L1518.proved (Cap.flag 9 11 Cut1L1519.proved Cut1L1520.proved))))) (Cap.flag 5 13 (Cap.flag 6 15 Cut1L1521.proved (Cap.flag 15 21 Cut1L1522.proved Cut1L1523.proved)) (Cap.flag 6 15 (Cap.flag 8 9 Cut1L1526.proved (Cap.flag 9 18 Cut1L1527.proved Cut1L1528.proved)) (Cap.flag 2 3 Cut1L1530.proved (Cap.flag 9 11 Cut1L1532.proved (Cap.flag 9 18 Cut1L1533.proved Cut1L1534.proved))))))))

theorem deepG15615 : Cap.Window after_cuts after_deep 15615 16060 :=
  Cap.leaf deepGraph15615 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.deepG15615
