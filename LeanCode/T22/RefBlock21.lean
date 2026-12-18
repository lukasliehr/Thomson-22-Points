import T22.RefRun

namespace T22.Labelled.Fold
set_option maxHeartbeats 20000000
set_option maxRecDepth 52000
set_option Elab.async false

private theorem step588 : Fast.pass 9 13 5 = true := by decide +kernel
private theorem step589 : Fast.pass 14 5 9 = true := by decide +kernel
private theorem step590 : Fast.pass 9 5 15 = true := by decide +kernel
private theorem step591 : Fast.pass 9 16 5 = true := by decide +kernel
private theorem step592 : Fast.pass 17 9 5 = true := by decide +kernel
private theorem step593 : Fast.pass 9 18 5 = true := by decide +kernel
private theorem step594 : Fast.pass 9 20 5 = true := by decide +kernel
private theorem step595 : Fast.pass 21 9 5 = true := by decide +kernel
private theorem step596 : Fast.pass 11 10 5 = true := by decide +kernel
private theorem step597 : Fast.pass 10 14 5 = true := by decide +kernel
private theorem step598 : Fast.pass 10 5 16 = true := by decide +kernel
private theorem step599 : Fast.pass 17 10 5 = true := by decide +kernel
private theorem step600 : Fast.pass 10 18 5 = true := by decide +kernel
private theorem step601 : Fast.pass 10 5 20 = true := by decide +kernel
private theorem step602 : Fast.pass 21 10 5 = true := by decide +kernel
private theorem step603 : Fast.pass 11 5 12 = true := by decide +kernel
private theorem step604 : Fast.pass 11 5 13 = true := by decide +kernel
private theorem step605 : Fast.pass 11 14 5 = true := by decide +kernel
private theorem step606 : Fast.pass 11 5 15 = true := by decide +kernel
private theorem step607 : Fast.pass 11 16 5 = true := by decide +kernel
private theorem step608 : Fast.pass 11 5 17 = true := by decide +kernel
private theorem step609 : Fast.pass 11 18 5 = true := by decide +kernel
private theorem step610 : Fast.pass 11 19 5 = true := by decide +kernel
private theorem step611 : Fast.pass 11 20 5 = true := by decide +kernel
private theorem step612 : Fast.pass 11 21 5 = true := by decide +kernel
private theorem step613 : Fast.pass 12 5 13 = true := by decide +kernel
private theorem step614 : Fast.pass 17 12 5 = true := by decide +kernel
private theorem step615 : Fast.pass 21 5 12 = true := by decide +kernel

theorem run21 : Run 588 28 :=
  fun k => by
    fin_cases k
    · exact step588
    · exact step589
    · exact step590
    · exact step591
    · exact step592
    · exact step593
    · exact step594
    · exact step595
    · exact step596
    · exact step597
    · exact step598
    · exact step599
    · exact step600
    · exact step601
    · exact step602
    · exact step603
    · exact step604
    · exact step605
    · exact step606
    · exact step607
    · exact step608
    · exact step609
    · exact step610
    · exact step611
    · exact step612
    · exact step613
    · exact step614
    · exact step615

end T22.Labelled.Fold
