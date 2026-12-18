import T22.RefRun

namespace T22.Labelled.Fold
set_option maxHeartbeats 20000000
set_option maxRecDepth 52000
set_option Elab.async false

private theorem step672 : Fast.pass 6 18 13 = true := by decide +kernel
private theorem step673 : Fast.pass 6 13 20 = true := by decide +kernel
private theorem step674 : Fast.pass 6 21 13 = true := by decide +kernel
private theorem step675 : Fast.pass 6 14 15 = true := by decide +kernel
private theorem step676 : Fast.pass 6 16 14 = true := by decide +kernel
private theorem step677 : Fast.pass 6 18 14 = true := by decide +kernel
private theorem step678 : Fast.pass 6 14 19 = true := by decide +kernel
private theorem step679 : Fast.pass 6 14 20 = true := by decide +kernel
private theorem step680 : Fast.pass 6 14 21 = true := by decide +kernel
private theorem step681 : Fast.pass 6 16 15 = true := by decide +kernel
private theorem step682 : Fast.pass 6 21 15 = true := by decide +kernel
private theorem step683 : Fast.pass 6 16 18 = true := by decide +kernel
private theorem step684 : Fast.pass 6 16 20 = true := by decide +kernel
private theorem step685 : Fast.pass 6 18 17 = true := by decide +kernel
private theorem step686 : Fast.pass 6 19 17 = true := by decide +kernel
private theorem step687 : Fast.pass 17 20 6 = true := by decide +kernel
private theorem step688 : Fast.pass 6 21 17 = true := by decide +kernel
private theorem step689 : Fast.pass 6 18 19 = true := by decide +kernel
private theorem step690 : Fast.pass 6 18 20 = true := by decide +kernel
private theorem step691 : Fast.pass 6 18 21 = true := by decide +kernel
private theorem step692 : Fast.pass 6 19 20 = true := by decide +kernel
private theorem step693 : Fast.pass 6 21 19 = true := by decide +kernel
private theorem step694 : Fast.pass 6 21 20 = true := by decide +kernel
private theorem step695 : Fast.pass 7 10 8 = true := by decide +kernel
private theorem step696 : Fast.pass 7 8 11 = true := by decide +kernel
private theorem step697 : Fast.pass 7 8 13 = true := by decide +kernel
private theorem step698 : Fast.pass 7 18 8 = true := by decide +kernel
private theorem step699 : Fast.pass 7 8 20 = true := by decide +kernel

theorem run24 : Run 672 28 :=
  fun k => by
    fin_cases k
    · exact step672
    · exact step673
    · exact step674
    · exact step675
    · exact step676
    · exact step677
    · exact step678
    · exact step679
    · exact step680
    · exact step681
    · exact step682
    · exact step683
    · exact step684
    · exact step685
    · exact step686
    · exact step687
    · exact step688
    · exact step689
    · exact step690
    · exact step691
    · exact step692
    · exact step693
    · exact step694
    · exact step695
    · exact step696
    · exact step697
    · exact step698
    · exact step699

end T22.Labelled.Fold
