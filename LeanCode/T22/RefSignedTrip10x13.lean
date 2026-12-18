import T22.RefSignedLinks10

namespace T22.Labelled.Seal
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000
set_option Elab.async false
private theorem cell1456 : signed10.pass 14 16 17 = true := by decide +kernel
private theorem cell1457 : signed10.pass 14 16 18 = true := by decide +kernel
private theorem cell1458 : signed10.pass 14 16 19 = true := by decide +kernel
private theorem cell1459 : signed10.pass 14 16 20 = true := by decide +kernel
private theorem cell1460 : signed10.pass 14 16 21 = true := by decide +kernel
private theorem cell1461 : signed10.pass 14 17 18 = true := by decide +kernel
private theorem cell1462 : signed10.pass 14 17 19 = true := by decide +kernel
private theorem cell1463 : signed10.pass 14 17 20 = true := by decide +kernel
private theorem cell1464 : signed10.pass 14 17 21 = true := by decide +kernel
private theorem cell1465 : signed10.pass 14 18 19 = true := by decide +kernel
private theorem cell1466 : signed10.pass 14 18 20 = true := by decide +kernel
private theorem cell1467 : signed10.pass 14 18 21 = true := by decide +kernel
private theorem cell1468 : signed10.pass 14 19 20 = true := by decide +kernel
private theorem cell1469 : signed10.pass 14 19 21 = true := by decide +kernel
private theorem cell1470 : signed10.pass 14 20 21 = true := by decide +kernel
private theorem cell1471 : signed10.pass 15 16 17 = true := by decide +kernel
private theorem cell1472 : signed10.pass 15 16 18 = true := by decide +kernel
private theorem cell1473 : signed10.pass 15 16 19 = true := by decide +kernel
private theorem cell1474 : signed10.pass 15 16 20 = true := by decide +kernel
private theorem cell1475 : signed10.pass 15 17 18 = true := by decide +kernel
private theorem cell1476 : signed10.pass 15 17 19 = true := by decide +kernel
private theorem cell1477 : signed10.pass 15 17 20 = true := by decide +kernel
private theorem cell1478 : signed10.pass 15 17 21 = true := by decide +kernel
private theorem cell1479 : signed10.pass 15 18 19 = true := by decide +kernel
private theorem cell1480 : signed10.pass 15 18 20 = true := by decide +kernel
private theorem cell1481 : signed10.pass 15 18 21 = true := by decide +kernel
private theorem cell1482 : signed10.pass 15 19 20 = true := by decide +kernel
private theorem cell1483 : signed10.pass 15 19 21 = true := by decide +kernel
private theorem cell1484 : signed10.pass 16 17 18 = true := by decide +kernel
private theorem cell1485 : signed10.pass 16 17 19 = true := by decide +kernel
private theorem cell1486 : signed10.pass 16 17 20 = true := by decide +kernel
private theorem cell1487 : signed10.pass 16 18 19 = true := by decide +kernel
private theorem cell1488 : signed10.pass 16 18 20 = true := by decide +kernel
private theorem cell1489 : signed10.pass 16 18 21 = true := by decide +kernel
private theorem cell1490 : signed10.pass 16 19 20 = true := by decide +kernel
private theorem cell1491 : signed10.pass 16 19 21 = true := by decide +kernel
private theorem cell1492 : signed10.pass 16 20 21 = true := by decide +kernel
private theorem cell1493 : signed10.pass 17 18 20 = true := by decide +kernel
private theorem cell1494 : signed10.pass 17 18 21 = true := by decide +kernel
private theorem cell1495 : signed10.pass 17 19 20 = true := by decide +kernel
private theorem cell1496 : signed10.pass 17 20 21 = true := by decide +kernel
private theorem cell1497 : signed10.pass 18 19 20 = true := by decide +kernel
private theorem cell1498 : signed10.pass 18 19 21 = true := by decide +kernel
private theorem cell1499 : signed10.pass 18 20 21 = true := by decide +kernel

theorem signed10_13 : entry10.Run signed10 1456 44 :=
  fun k => by
    fin_cases k
    · exact cell1456
    · exact cell1457
    · exact cell1458
    · exact cell1459
    · exact cell1460
    · exact cell1461
    · exact cell1462
    · exact cell1463
    · exact cell1464
    · exact cell1465
    · exact cell1466
    · exact cell1467
    · exact cell1468
    · exact cell1469
    · exact cell1470
    · exact cell1471
    · exact cell1472
    · exact cell1473
    · exact cell1474
    · exact cell1475
    · exact cell1476
    · exact cell1477
    · exact cell1478
    · exact cell1479
    · exact cell1480
    · exact cell1481
    · exact cell1482
    · exact cell1483
    · exact cell1484
    · exact cell1485
    · exact cell1486
    · exact cell1487
    · exact cell1488
    · exact cell1489
    · exact cell1490
    · exact cell1491
    · exact cell1492
    · exact cell1493
    · exact cell1494
    · exact cell1495
    · exact cell1496
    · exact cell1497
    · exact cell1498
    · exact cell1499

end T22.Labelled.Seal
