import T22.RefRun

namespace T22.Labelled.Fold
set_option maxHeartbeats 20000000
set_option maxRecDepth 52000
set_option Elab.async false

private theorem step532 : Fast.pass 11 19 4 = true := by decide +kernel
private theorem step533 : Fast.pass 11 20 4 = true := by decide +kernel
private theorem step534 : Fast.pass 11 21 4 = true := by decide +kernel
private theorem step535 : Fast.pass 4 13 18 = true := by decide +kernel
private theorem step536 : Fast.pass 4 13 20 = true := by decide +kernel
private theorem step537 : Fast.pass 4 20 14 = true := by decide +kernel
private theorem step538 : Fast.pass 4 16 18 = true := by decide +kernel
private theorem step539 : Fast.pass 17 4 18 = true := by decide +kernel
private theorem step540 : Fast.pass 17 4 20 = true := by decide +kernel
private theorem step541 : Fast.pass 4 19 18 = true := by decide +kernel
private theorem step542 : Fast.pass 4 20 18 = true := by decide +kernel
private theorem step543 : Fast.pass 4 21 18 = true := by decide +kernel
private theorem step544 : Fast.pass 4 19 20 = true := by decide +kernel
private theorem step545 : Fast.pass 4 21 20 = true := by decide +kernel
private theorem step546 : Fast.pass 7 5 6 = true := by decide +kernel
private theorem step547 : Fast.pass 6 8 5 = true := by decide +kernel
private theorem step548 : Fast.pass 6 9 5 = true := by decide +kernel
private theorem step549 : Fast.pass 6 10 5 = true := by decide +kernel
private theorem step550 : Fast.pass 11 6 5 = true := by decide +kernel
private theorem step551 : Fast.pass 6 5 12 = true := by decide +kernel
private theorem step552 : Fast.pass 6 13 5 = true := by decide +kernel
private theorem step553 : Fast.pass 6 14 5 = true := by decide +kernel
private theorem step554 : Fast.pass 6 5 15 = true := by decide +kernel
private theorem step555 : Fast.pass 6 16 5 = true := by decide +kernel
private theorem step556 : Fast.pass 6 17 5 = true := by decide +kernel
private theorem step557 : Fast.pass 6 18 5 = true := by decide +kernel
private theorem step558 : Fast.pass 6 20 5 = true := by decide +kernel
private theorem step559 : Fast.pass 6 21 5 = true := by decide +kernel

theorem run19 : Run 532 28 :=
  fun k => by
    fin_cases k
    · exact step532
    · exact step533
    · exact step534
    · exact step535
    · exact step536
    · exact step537
    · exact step538
    · exact step539
    · exact step540
    · exact step541
    · exact step542
    · exact step543
    · exact step544
    · exact step545
    · exact step546
    · exact step547
    · exact step548
    · exact step549
    · exact step550
    · exact step551
    · exact step552
    · exact step553
    · exact step554
    · exact step555
    · exact step556
    · exact step557
    · exact step558
    · exact step559

end T22.Labelled.Fold
