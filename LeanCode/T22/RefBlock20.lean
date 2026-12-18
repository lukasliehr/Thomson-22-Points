import T22.RefRun

namespace T22.Labelled.Fold
set_option maxHeartbeats 20000000
set_option maxRecDepth 52000
set_option Elab.async false

private theorem step560 : Fast.pass 7 5 8 = true := by decide +kernel
private theorem step561 : Fast.pass 7 9 5 = true := by decide +kernel
private theorem step562 : Fast.pass 7 10 5 = true := by decide +kernel
private theorem step563 : Fast.pass 7 5 11 = true := by decide +kernel
private theorem step564 : Fast.pass 7 12 5 = true := by decide +kernel
private theorem step565 : Fast.pass 7 5 13 = true := by decide +kernel
private theorem step566 : Fast.pass 7 5 14 = true := by decide +kernel
private theorem step567 : Fast.pass 7 15 5 = true := by decide +kernel
private theorem step568 : Fast.pass 7 5 16 = true := by decide +kernel
private theorem step569 : Fast.pass 7 17 5 = true := by decide +kernel
private theorem step570 : Fast.pass 7 18 5 = true := by decide +kernel
private theorem step571 : Fast.pass 7 5 20 = true := by decide +kernel
private theorem step572 : Fast.pass 7 21 5 = true := by decide +kernel
private theorem step573 : Fast.pass 9 5 8 = true := by decide +kernel
private theorem step574 : Fast.pass 10 8 5 = true := by decide +kernel
private theorem step575 : Fast.pass 11 5 8 = true := by decide +kernel
private theorem step576 : Fast.pass 12 8 5 = true := by decide +kernel
private theorem step577 : Fast.pass 5 8 13 = true := by decide +kernel
private theorem step578 : Fast.pass 14 5 8 = true := by decide +kernel
private theorem step579 : Fast.pass 15 8 5 = true := by decide +kernel
private theorem step580 : Fast.pass 16 8 5 = true := by decide +kernel
private theorem step581 : Fast.pass 17 5 8 = true := by decide +kernel
private theorem step582 : Fast.pass 18 8 5 = true := by decide +kernel
private theorem step583 : Fast.pass 8 5 20 = true := by decide +kernel
private theorem step584 : Fast.pass 21 5 8 = true := by decide +kernel
private theorem step585 : Fast.pass 10 5 9 = true := by decide +kernel
private theorem step586 : Fast.pass 11 9 5 = true := by decide +kernel
private theorem step587 : Fast.pass 12 9 5 = true := by decide +kernel

theorem run20 : Run 560 28 :=
  fun k => by
    fin_cases k
    · exact step560
    · exact step561
    · exact step562
    · exact step563
    · exact step564
    · exact step565
    · exact step566
    · exact step567
    · exact step568
    · exact step569
    · exact step570
    · exact step571
    · exact step572
    · exact step573
    · exact step574
    · exact step575
    · exact step576
    · exact step577
    · exact step578
    · exact step579
    · exact step580
    · exact step581
    · exact step582
    · exact step583
    · exact step584
    · exact step585
    · exact step586
    · exact step587

end T22.Labelled.Fold
