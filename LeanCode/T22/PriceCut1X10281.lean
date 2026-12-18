import T22.LocalMeshCount
import T22.PriceCapStage
import T22.ParamForestLedger
import T22.PriceCut1R0845
import T22.PriceCut1R0856
import T22.PriceCut1R0864
import T22.PriceCut1R0874
import T22.PriceCut1R0882
import T22.PriceCut1R0893
import T22.PriceCut1R0900
import T22.PriceCut1R0912
import T22.PriceCut1R0923
import T22.PriceCut1R0929
import T22.PriceCut1R0938
import T22.PriceCut1R0946
import T22.PriceCut1R0953
import T22.PriceCut1R0961
import T22.PriceCut1R0969
import T22.PriceCut1R0976
import T22.PriceCut1R0984
import T22.PriceCut1R0993
import T22.PriceCut1R1004
import T22.PriceCut1R1012
import T22.PriceCut1R1020
import T22.PriceCut1R1029
import T22.PriceCut1R1036
import T22.PriceCut1R1046
import T22.PriceCut1R1054
import T22.PriceCut1R1063
import T22.PriceCut1R1072
import T22.PriceCut1R1082
import T22.PriceCut1R1089


/-! A necessary mesh count precludes every marking in this tree. -/
namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem deepG10281 : MeshGate.Forest 3 after_cuts after_deep 10281 10410 :=
  MeshGate.cut (k := 10281) (MeshGate.reject (by decide +kernel)) (by decide +kernel)
end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.deepG10281

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem deepGraph10410 : Cap.Closed (Census.weak.row 10410) :=
  Cap.done (Cap.flag 13 15 (Cap.flag 7 17 (Cap.flag 18 20 Cut1L0845.proved (Cap.flag 6 15 Cut1L0847.proved (Cap.flag 1 9 Cut1L0849.proved (Cap.flag 4 12 Cut1L0851.proved Cut1L0852.proved)))) (Cap.flag 6 15 (Cap.flag 12 20 Cut1L0855.proved (Cap.flag 4 12 Cut1L0856.proved Cut1L0857.proved)) (Cap.flag 1 9 (Cap.flag 4 12 Cut1L0860.proved (Cap.flag 12 20 Cut1L0861.proved (Cap.flag 5 6 Cut1L0862.proved (Cap.flag 7 16 Cut1L0863.proved Cut1L0864.proved)))) (Cap.flag 5 6 (Cap.flag 4 12 Cut1L0867.proved Cut1L0868.proved) (Cap.flag 4 12 Cut1L0870.proved (Cap.flag 8 18 (Cap.flag 12 20 Cut1L0872.proved (Cap.flag 7 16 Cut1L0873.proved (Cap.flag 1 7 Cut1L0874.proved Cut1L0875.proved))) (Cap.flag 7 16 Cut1L0877.proved (Cap.flag 1 7 Cut1L0878.proved (Cap.flag 18 20 Cut1L0880.proved Cut1L0881.proved))))))))) (Cap.flag 1 9 (Cap.flag 6 15 Cut1L0882.proved (Cap.flag 5 6 Cut1L0884.proved Cut1L0885.proved)) (Cap.flag 5 6 Cut1L0887.proved (Cap.flag 12 20 Cut1L0889.proved (Cap.flag 7 17 Cut1L0891.proved (Cap.flag 4 12 Cut1L0893.proved Cut1L0894.proved))))))

theorem deepG10410 : Cap.Window after_cuts after_deep 10410 10424 :=
  Cap.leaf deepGraph10410 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.deepG10410

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem deepGraph10424 : Cap.Closed (Census.weak.row 10424) :=
  Cap.done (Cap.flag 4 12 (Cap.flag 14 19 Cut1L0896.proved (Cap.flag 19 20 Cut1L0897.proved (Cap.flag 1 8 (Cap.flag 17 18 Cut1L0898.proved (Cap.flag 1 2 Cut1L0899.proved (Cap.flag 11 12 Cut1L0900.proved Cut1L0901.proved))) Cut1L0905.proved))) (Cap.flag 17 18 (Cap.flag 17 20 (Cap.flag 14 19 Cut1L0908.proved (Cap.flag 19 20 Cut1L0910.proved (Cap.flag 18 19 Cut1L0911.proved (Cap.flag 1 8 Cut1L0912.proved Cut1L0915.proved)))) (Cap.flag 14 19 Cut1L0918.proved (Cap.flag 18 19 Cut1L0919.proved (Cap.flag 0 3 Cut1L0920.proved Cut1L0921.proved)))) (Cap.flag 18 19 (Cap.flag 14 19 Cut1L0923.proved (Cap.flag 11 12 Cut1L0924.proved (Cap.flag 0 2 Cut1L0925.proved (Cap.flag 12 13 Cut1L0926.proved (Cap.flag 1 2 Cut1L0927.proved (Cap.flag 0 6 Cut1L0928.proved (Cap.flag 0 3 Cut1L0929.proved Cut1L0930.proved))))))) (Cap.flag 14 19 (Cap.flag 6 14 Cut1L0932.proved Cut1L0934.proved) (Cap.flag 19 20 Cut1L0935.proved (Cap.flag 0 3 (Cap.flag 12 19 Cut1L0937.proved (Cap.flag 11 12 Cut1L0938.proved Cut1L0939.proved)) (Cap.flag 12 19 Cut1L0941.proved (Cap.flag 8 10 Cut1L0942.proved (Cap.flag 12 13 Cut1L0944.proved (Cap.flag 3 12 Cut1L0945.proved (Cap.flag 11 12 Cut1L0946.proved (Cap.flag 0 5 Cut1L0947.proved (Cap.flag 0 2 Cut1L0948.proved (Cap.flag 0 6 Cut1L0949.proved Cut1L0950.proved))))))))))))))

theorem deepG10424 : Cap.Window after_cuts after_deep 10424 12262 :=
  Cap.leaf deepGraph10424 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.deepG10424

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem deepGraph12262 : Cap.Closed (Census.weak.row 12262) :=
  Cap.done (Cap.flag 15 21 (Cap.flag 9 15 (Cap.flag 0 6 (Cap.flag 13 18 (Cap.flag 4 10 Cut1L0951.proved Cut1L0953.proved) (Cap.flag 10 16 Cut1L0955.proved (Cap.flag 14 15 Cut1L0956.proved Cut1L0958.proved))) (Cap.flag 10 16 Cut1L0959.proved (Cap.flag 14 15 (Cap.flag 6 7 Cut1L0960.proved (Cap.flag 3 9 Cut1L0961.proved Cut1L0962.proved)) Cut1L0964.proved))) (Cap.flag 3 9 Cut1L0965.proved (Cap.flag 10 16 Cut1L0967.proved (Cap.flag 13 14 Cut1L0968.proved (Cap.flag 18 21 Cut1L0969.proved (Cap.flag 1 8 Cut1L0970.proved (Cap.flag 14 19 Cut1L0971.proved (Cap.flag 2 9 Cut1L0972.proved (Cap.flag 9 10 Cut1L0973.proved Cut1L0974.proved))))))))) (Cap.flag 18 21 Cut1L0976.proved (Cap.flag 19 21 Cut1L0978.proved (Cap.flag 10 16 Cut1L0980.proved (Cap.flag 9 15 (Cap.flag 3 9 Cut1L0981.proved (Cap.flag 1 8 Cut1L0982.proved (Cap.flag 0 2 Cut1L0983.proved (Cap.flag 14 19 Cut1L0984.proved (Cap.flag 13 14 Cut1L0985.proved Cut1L0986.proved))))) (Cap.flag 3 9 Cut1L0988.proved Cut1L0989.proved))))))

theorem deepG12262 : Cap.Window after_cuts after_deep 12262 12274 :=
  Cap.leaf deepGraph12262 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.deepG12262

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem deepGraph12274 : Cap.Closed (Census.weak.row 12274) :=
  Cap.done (Cap.flag 8 17 (Cap.flag 14 20 (Cap.flag 8 10 Cut1L0991.proved (Cap.flag 6 14 Cut1L0993.proved Cut1L0994.proved)) (Cap.flag 11 18 Cut1L0996.proved (Cap.flag 6 14 (Cap.flag 8 10 Cut1L0999.proved Cut1L1001.proved) (Cap.flag 0 1 Cut1L1003.proved Cut1L1004.proved)))) (Cap.flag 17 20 (Cap.flag 8 10 (Cap.flag 11 18 Cut1L1006.proved (Cap.flag 0 1 Cut1L1007.proved (Cap.flag 0 3 Cut1L1008.proved Cut1L1009.proved))) (Cap.flag 11 18 Cut1L1011.proved (Cap.flag 0 1 Cut1L1012.proved Cut1L1013.proved))) (Cap.flag 14 20 (Cap.flag 6 14 Cut1L1015.proved Cut1L1016.proved) (Cap.flag 0 1 (Cap.flag 11 18 Cut1L1018.proved (Cap.flag 16 21 Cut1L1019.proved Cut1L1020.proved)) (Cap.flag 0 3 Cut1L1022.proved (Cap.flag 2 10 Cut1L1024.proved (Cap.flag 11 18 Cut1L1025.proved Cut1L1026.proved)))))))

theorem deepG12274 : Cap.Window after_cuts after_deep 12274 12360 :=
  Cap.leaf deepGraph12274 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.deepG12274

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem deepGraph12360 : Cap.Closed (Census.weak.row 12360) :=
  Cap.done (Cap.flag 5 13 (Cap.flag 7 17 (Cap.flag 17 21 (Cap.flag 3 4 Cut1L1027.proved (Cap.flag 15 21 Cut1L1029.proved (Cap.flag 2 3 Cut1L1031.proved (Cap.flag 3 11 Cut1L1032.proved (Cap.flag 3 9 Cut1L1033.proved (Cap.flag 3 10 Cut1L1034.proved (Cap.flag 3 12 Cut1L1035.proved (Cap.flag 0 3 Cut1L1036.proved Cut1L1037.proved)))))))) (Cap.flag 2 3 Cut1L1039.proved (Cap.flag 3 4 Cut1L1040.proved (Cap.flag 3 9 Cut1L1042.proved (Cap.flag 3 10 Cut1L1044.proved (Cap.flag 3 11 Cut1L1046.proved (Cap.flag 3 12 Cut1L1047.proved (Cap.flag 0 3 Cut1L1048.proved Cut1L1049.proved)))))))) (Cap.flag 17 21 (Cap.flag 3 4 Cut1L1051.proved (Cap.flag 0 3 Cut1L1053.proved (Cap.flag 2 3 Cut1L1054.proved (Cap.flag 3 9 Cut1L1055.proved (Cap.flag 3 10 Cut1L1057.proved (Cap.flag 3 11 Cut1L1059.proved (Cap.flag 3 12 Cut1L1060.proved Cut1L1061.proved))))))) (Cap.flag 3 4 Cut1L1063.proved (Cap.flag 3 10 Cut1L1065.proved (Cap.flag 3 9 Cut1L1067.proved (Cap.flag 2 3 Cut1L1068.proved (Cap.flag 3 11 Cut1L1069.proved Cut1L1070.proved))))))) (Cap.flag 3 4 (Cap.flag 2 3 Cut1L1072.proved (Cap.flag 3 9 Cut1L1074.proved Cut1L1075.proved)) (Cap.flag 0 3 Cut1L1077.proved (Cap.flag 3 10 (Cap.flag 9 17 Cut1L1079.proved Cut1L1080.proved) (Cap.flag 3 9 (Cap.flag 10 17 Cut1L1082.proved (Cap.flag 3 12 Cut1L1083.proved Cut1L1084.proved)) (Cap.flag 2 3 Cut1L1086.proved (Cap.flag 3 12 Cut1L1087.proved (Cap.flag 3 11 Cut1L1088.proved (Cap.flag 13 19 Cut1L1089.proved Cut1L1090.proved)))))))))

theorem deepG12360 : Cap.Window after_cuts after_deep 12360 13840 :=
  Cap.leaf deepGraph12360 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.deepG12360
