import T22.PriceCapStage
import T22.ParamForestLedger
import T22.PriceCut1R1089
import T22.PriceCut1R1097
import T22.PriceCut1R1104
import T22.PriceCut1R1112
import T22.PriceCut1R1123
import T22.PriceCut1R1131
import T22.PriceCut1R1140
import T22.PriceCut1R1149
import T22.PriceCut1R1158
import T22.PriceCut1R1168
import T22.PriceCut1R1176
import T22.PriceCut1R1187
import T22.PriceCut1R1196
import T22.PriceCut1R1205
import T22.PriceCut1R1216
import T22.PriceCut1R1224
import T22.PriceCut1R1231
import T22.PriceCut1R1240
import T22.PriceCut1R1248
import T22.PriceCut1R1258
import T22.ParamFCase1_1259
import T22.PriceCut1R1266
import T22.PriceCut1R1276
import T22.PriceCut1R1285
import T22.PriceCut1R1294
import T22.PriceCut1R1302
import T22.PriceCut1R1314
import T22.PriceCut1R1322
import T22.PriceCut1R1332
import T22.PriceCut1R1341
import T22.PriceCut1R1351
import T22.PriceCut1R1359
import T22.PriceCut1R1372
import T22.PriceCut1R1380
import T22.PriceCut1R1389
import T22.PriceCut1R1399
import T22.PriceCut1R1408
import T22.PriceCut1R1416
import T22.PriceCut1R1426
import T22.PriceCut1R1434
import T22.PriceCut1R1445
import T22.PriceCut1R1455


namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem deepGraph13840 : Cap.Closed (Census.weak.row 13840) :=
  Cap.done (Cap.flag 1 2 (Cap.flag 15 16 (Cap.flag 14 15 (Cap.flag 10 11 Cut1L1091.proved (Cap.flag 6 12 Cut1L1092.proved Cut1L1093.proved)) (Cap.flag 10 11 Cut1L1095.proved (Cap.flag 7 15 Cut1L1097.proved (Cap.flag 8 15 Cut1L1098.proved (Cap.flag 6 12 Cut1L1099.proved (Cap.flag 17 21 Cut1L1100.proved Cut1L1101.proved)))))) (Cap.flag 14 15 (Cap.flag 1 6 Cut1L1103.proved (Cap.flag 6 12 Cut1L1104.proved (Cap.flag 10 11 Cut1L1106.proved (Cap.flag 17 21 Cut1L1107.proved (Cap.flag 13 20 Cut1L1108.proved Cut1L1109.proved))))) (Cap.flag 10 11 (Cap.flag 9 15 Cut1L1111.proved Cut1L1112.proved) (Cap.flag 2 10 (Cap.flag 6 12 Cut1L1114.proved Cut1L1115.proved) (Cap.flag 6 12 Cut1L1117.proved (Cap.flag 1 6 Cut1L1119.proved (Cap.flag 17 21 Cut1L1121.proved (Cap.flag 13 20 Cut1L1123.proved (Cap.flag 8 15 Cut1L1125.proved Cut1L1126.proved))))))))) (Cap.flag 2 10 (Cap.flag 1 6 (Cap.flag 9 15 Cut1L1128.proved (Cap.flag 7 15 Cut1L1129.proved (Cap.flag 14 15 Cut1L1130.proved Cut1L1131.proved))) (Cap.flag 7 15 Cut1L1133.proved (Cap.flag 14 15 (Cap.flag 9 15 Cut1L1135.proved Cut1L1136.proved) (Cap.flag 9 15 Cut1L1138.proved (Cap.flag 15 16 Cut1L1139.proved Cut1L1140.proved))))) (Cap.flag 1 6 (Cap.flag 13 20 (Cap.flag 7 15 Cut1L1142.proved Cut1L1143.proved) (Cap.flag 15 16 (Cap.flag 7 15 Cut1L1145.proved Cut1L1146.proved) (Cap.flag 7 15 Cut1L1148.proved (Cap.flag 14 15 Cut1L1149.proved (Cap.flag 15 20 Cut1L1150.proved Cut1L1151.proved))))) (Cap.flag 15 16 (Cap.flag 17 21 Cut1L1153.proved (Cap.flag 10 11 Cut1L1155.proved Cut1L1156.proved)) (Cap.flag 14 15 (Cap.flag 13 20 Cut1L1158.proved (Cap.flag 9 15 Cut1L1160.proved Cut1L1161.proved)) (Cap.flag 15 20 Cut1L1163.proved (Cap.flag 13 20 (Cap.flag 15 21 Cut1L1165.proved Cut1L1166.proved) (Cap.flag 17 21 Cut1L1168.proved (Cap.flag 15 21 Cut1L1170.proved (Cap.flag 8 15 Cut1L1171.proved Cut1L1172.proved))))))))))

theorem deepG13840 : Cap.Window after_cuts after_deep 13840 14067 :=
  Cap.leaf deepGraph13840 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.deepG13840

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem deepGraph14067 : Cap.Closed (Census.weak.row 14067) :=
  Cap.done (Cap.flag 9 10 (Cap.flag 0 4 (Cap.flag 14 21 (Cap.flag 1 7 (Cap.flag 11 12 Cut1L1173.proved Cut1L1175.proved) Cut1L1176.proved) (Cap.flag 11 12 (Cap.flag 17 21 Cut1L1178.proved Cut1L1179.proved) Cut1L1181.proved)) (Cap.flag 12 14 (Cap.flag 14 21 (Cap.flag 1 7 Cut1L1183.proved Cut1L1185.proved) (Cap.flag 18 20 Cut1L1187.proved (Cap.flag 17 21 Cut1L1189.proved Cut1L1190.proved))) (Cap.flag 12 20 Cut1L1191.proved (Cap.flag 12 13 Cut1L1193.proved (Cap.flag 18 20 Cut1L1194.proved (Cap.flag 7 14 Cut1L1196.proved (Cap.flag 5 12 Cut1L1197.proved Cut1L1198.proved))))))) (Cap.flag 0 4 (Cap.flag 10 18 Cut1L1200.proved (Cap.flag 1 9 Cut1L1202.proved (Cap.flag 11 18 Cut1L1204.proved (Cap.flag 18 20 Cut1L1205.proved Cut1L1206.proved)))) (Cap.flag 12 14 (Cap.flag 14 21 (Cap.flag 18 20 Cut1L1209.proved (Cap.flag 1 9 Cut1L1211.proved Cut1L1212.proved)) (Cap.flag 18 20 Cut1L1214.proved (Cap.flag 1 9 Cut1L1216.proved (Cap.flag 17 21 Cut1L1217.proved Cut1L1218.proved)))) (Cap.flag 12 20 Cut1L1219.proved (Cap.flag 18 20 (Cap.flag 7 14 Cut1L1221.proved Cut1L1222.proved) (Cap.flag 7 14 (Cap.flag 1 7 Cut1L1224.proved Cut1L1225.proved) (Cap.flag 12 13 Cut1L1227.proved (Cap.flag 1 9 Cut1L1228.proved (Cap.flag 5 12 Cut1L1229.proved Cut1L1230.proved)))))))))

theorem deepG14067 : Cap.Window after_cuts after_deep 14067 14121 :=
  Cap.leaf deepGraph14067 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.deepG14067

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem deepGraph14121 : Cap.Closed (Census.weak.row 14121) :=
  Cap.done (Cap.flag 0 3 (Cap.flag 8 15 (Cap.flag 17 21 (Cap.flag 6 15 (Cap.flag 15 20 Cut1L1231.proved (Cap.flag 15 21 Cut1L1232.proved (Cap.flag 0 6 Cut1L1233.proved (Cap.flag 10 18 Cut1L1234.proved Cut1L1235.proved)))) (Cap.flag 0 6 Cut1L1239.proved (Cap.flag 15 20 Cut1L1240.proved Cut1L1241.proved))) (Cap.flag 15 20 Cut1L1243.proved (Cap.flag 15 21 Cut1L1244.proved (Cap.flag 1 8 Cut1L1246.proved (Cap.flag 10 17 Cut1L1247.proved Cut1L1248.proved))))) (Cap.flag 15 20 Cut1L1250.proved (Cap.flag 15 21 Cut1L1251.proved (Cap.flag 1 8 Cut1L1253.proved (Cap.flag 3 12 Cut1L1255.proved Cut1L1256.proved))))) (Cap.flag 3 12 (Cap.flag 8 15 (Cap.flag 17 21 (Cap.flag 6 15 (Cap.flag 12 20 (Cap.flag 0 6 Cut1L1258.proved (Cap.flag 15 20 (Cap.prior FCase1_1259.proved) Cut1L1260.proved)) (Cap.flag 0 6 Cut1L1261.proved Cut1L1262.proved)) (Cap.flag 0 6 Cut1L1264.proved (Cap.flag 1 8 Cut1L1265.proved Cut1L1266.proved))) (Cap.flag 15 20 Cut1L1268.proved (Cap.flag 15 21 Cut1L1269.proved (Cap.flag 1 8 Cut1L1271.proved Cut1L1272.proved)))) (Cap.flag 1 8 Cut1L1274.proved (Cap.flag 15 20 Cut1L1276.proved (Cap.flag 15 21 Cut1L1277.proved Cut1L1278.proved)))) (Cap.flag 1 8 (Cap.flag 15 21 Cut1L1280.proved (Cap.flag 15 20 Cut1L1282.proved (Cap.flag 8 15 Cut1L1283.proved Cut1L1285.proved))) (Cap.flag 15 21 (Cap.flag 10 17 Cut1L1286.proved Cut1L1287.proved) (Cap.flag 15 20 Cut1L1289.proved (Cap.flag 0 6 Cut1L1291.proved (Cap.flag 10 17 Cut1L1293.proved (Cap.flag 2 10 Cut1L1294.proved (Cap.flag 1 9 Cut1L1295.proved (Cap.flag 3 10 Cut1L1296.proved Cut1L1297.proved))))))))))

theorem deepG14121 : Cap.Window after_cuts after_deep 14121 15187 :=
  Cap.leaf deepGraph14121 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.deepG14121

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem deepGraph15187 : Cap.Closed (Census.weak.row 15187) :=
  Cap.done (Cap.flag 16 20 (Cap.flag 2 9 Cut1L1298.proved Cut1L1300.proved) (Cap.flag 2 9 (Cap.flag 15 20 Cut1L1302.proved (Cap.flag 6 7 (Cap.flag 12 18 (Cap.flag 12 20 Cut1L1306.proved Cut1L1307.proved) (Cap.flag 20 21 Cut1L1309.proved Cut1L1310.proved)) (Cap.flag 20 21 Cut1L1312.proved (Cap.flag 7 17 Cut1L1314.proved (Cap.flag 10 18 Cut1L1315.proved (Cap.flag 0 6 Cut1L1316.proved Cut1L1317.proved)))))) (Cap.flag 20 21 (Cap.flag 6 7 (Cap.flag 15 20 Cut1L1319.proved Cut1L1320.proved) (Cap.flag 15 20 Cut1L1322.proved (Cap.flag 0 4 Cut1L1323.proved Cut1L1325.proved))) (Cap.flag 15 20 (Cap.flag 6 7 Cut1L1327.proved Cut1L1329.proved) (Cap.flag 6 7 (Cap.flag 7 17 Cut1L1331.proved (Cap.flag 10 18 Cut1L1332.proved (Cap.flag 12 18 Cut1L1333.proved Cut1L1335.proved))) (Cap.flag 7 17 Cut1L1336.proved (Cap.flag 0 4 (Cap.flag 14 20 Cut1L1339.proved (Cap.flag 6 14 Cut1L1340.proved (Cap.flag 0 6 Cut1L1341.proved Cut1L1342.proved))) Cut1L1343.proved)))))))

theorem deepG15187 : Cap.Window after_cuts after_deep 15187 15466 :=
  Cap.leaf deepGraph15187 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.deepG15187

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem deepGraph15466 : Cap.Closed (Census.weak.row 15466) :=
  Cap.done (Cap.flag 14 16 (Cap.flag 8 10 (Cap.flag 0 5 (Cap.flag 2 11 (Cap.flag 1 8 Cut1L1345.proved Cut1L1348.proved) (Cap.flag 19 21 Cut1L1350.proved Cut1L1351.proved)) (Cap.flag 19 21 Cut1L1353.proved (Cap.flag 4 12 Cut1L1354.proved (Cap.flag 12 19 Cut1L1355.proved (Cap.flag 17 19 Cut1L1356.proved Cut1L1357.proved))))) (Cap.flag 8 18 Cut1L1359.proved (Cap.flag 8 16 Cut1L1361.proved Cut1L1362.proved))) (Cap.flag 0 5 (Cap.flag 8 16 Cut1L1365.proved (Cap.flag 4 12 Cut1L1368.proved (Cap.flag 17 19 Cut1L1370.proved (Cap.flag 19 21 Cut1L1372.proved (Cap.flag 12 19 Cut1L1373.proved (Cap.flag 1 2 Cut1L1374.proved Cut1L1375.proved)))))) (Cap.flag 4 12 (Cap.flag 8 16 Cut1L1377.proved Cut1L1378.proved) (Cap.flag 8 16 (Cap.flag 8 10 Cut1L1380.proved Cut1L1381.proved) (Cap.flag 17 19 (Cap.flag 5 14 Cut1L1383.proved Cut1L1384.proved) (Cap.flag 5 14 Cut1L1386.proved (Cap.flag 12 13 Cut1L1388.proved Cut1L1389.proved)))))))

theorem deepG15466 : Cap.Window after_cuts after_deep 15466 15610 :=
  Cap.leaf deepGraph15466 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.deepG15466

namespace T22.Price.Chart.Forest.Ledger
open Stages
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000
set_option Elab.async false

theorem deepGraph15610 : Cap.Closed (Census.weak.row 15610) :=
  Cap.done (Cap.flag 10 17 (Cap.flag 17 21 (Cap.flag 4 12 (Cap.flag 14 21 Cut1L1391.proved Cut1L1392.proved) (Cap.flag 0 4 Cut1L1394.proved Cut1L1396.proved)) (Cap.flag 4 12 (Cap.flag 0 4 Cut1L1398.proved (Cap.flag 1 6 Cut1L1399.proved Cut1L1400.proved)) (Cap.flag 0 4 (Cap.flag 1 6 Cut1L1402.proved Cut1L1403.proved) (Cap.flag 9 16 Cut1L1405.proved (Cap.flag 7 16 Cut1L1407.proved Cut1L1408.proved))))) (Cap.flag 0 4 (Cap.flag 9 16 (Cap.flag 14 21 (Cap.flag 17 21 Cut1L1410.proved (Cap.flag 3 10 Cut1L1411.proved (Cap.flag 4 12 Cut1L1412.proved Cut1L1413.proved))) (Cap.flag 4 12 Cut1L1415.proved (Cap.flag 1 6 Cut1L1416.proved Cut1L1417.proved))) (Cap.flag 6 15 (Cap.flag 14 21 Cut1L1419.proved Cut1L1421.proved) (Cap.flag 1 6 Cut1L1423.proved (Cap.flag 4 12 Cut1L1425.proved (Cap.flag 3 10 Cut1L1426.proved (Cap.flag 7 16 Cut1L1427.proved (Cap.flag 12 18 Cut1L1428.proved Cut1L1429.proved))))))) (Cap.flag 9 16 (Cap.flag 4 12 (Cap.flag 17 21 Cut1L1431.proved (Cap.flag 1 6 Cut1L1433.proved Cut1L1434.proved)) (Cap.flag 6 15 Cut1L1438.proved (Cap.flag 1 6 Cut1L1440.proved (Cap.flag 0 2 Cut1L1441.proved (Cap.flag 7 16 Cut1L1442.proved Cut1L1443.proved))))) (Cap.flag 1 6 Cut1L1445.proved (Cap.flag 4 12 (Cap.flag 17 21 (Cap.flag 0 2 Cut1L1447.proved (Cap.flag 6 15 Cut1L1448.proved Cut1L1449.proved)) (Cap.flag 7 16 Cut1L1452.proved Cut1L1453.proved)) (Cap.flag 6 15 Cut1L1455.proved (Cap.flag 0 2 Cut1L1457.proved (Cap.flag 3 10 Cut1L1458.proved Cut1L1459.proved))))))))

theorem deepG15610 : Cap.Window after_cuts after_deep 15610 15615 :=
  Cap.leaf deepGraph15610 (by decide +kernel)

end T22.Price.Chart.Forest.Ledger
#print axioms T22.Price.Chart.Forest.Ledger.deepG15610
