import T22.RefRun

namespace T22.Labelled.Fold
set_option maxHeartbeats 20000000
set_option maxRecDepth 52000
set_option Elab.async false

private theorem step644 : Fast.pass 6 8 20 = true := by decide +kernel
private theorem step645 : Fast.pass 6 9 13 = true := by decide +kernel
private theorem step646 : Fast.pass 6 9 14 = true := by decide +kernel
private theorem step647 : Fast.pass 6 16 9 = true := by decide +kernel
private theorem step648 : Fast.pass 17 9 6 = true := by decide +kernel
private theorem step649 : Fast.pass 6 9 20 = true := by decide +kernel
private theorem step650 : Fast.pass 6 9 21 = true := by decide +kernel
private theorem step651 : Fast.pass 6 10 13 = true := by decide +kernel
private theorem step652 : Fast.pass 6 10 14 = true := by decide +kernel
private theorem step653 : Fast.pass 6 10 16 = true := by decide +kernel
private theorem step654 : Fast.pass 6 10 20 = true := by decide +kernel
private theorem step655 : Fast.pass 6 10 21 = true := by decide +kernel
private theorem step656 : Fast.pass 6 11 13 = true := by decide +kernel
private theorem step657 : Fast.pass 11 14 6 = true := by decide +kernel
private theorem step658 : Fast.pass 6 16 11 = true := by decide +kernel
private theorem step659 : Fast.pass 6 11 17 = true := by decide +kernel
private theorem step660 : Fast.pass 11 19 6 = true := by decide +kernel
private theorem step661 : Fast.pass 11 6 20 = true := by decide +kernel
private theorem step662 : Fast.pass 11 21 6 = true := by decide +kernel
private theorem step663 : Fast.pass 6 14 12 = true := by decide +kernel
private theorem step664 : Fast.pass 6 16 12 = true := by decide +kernel
private theorem step665 : Fast.pass 17 12 6 = true := by decide +kernel
private theorem step666 : Fast.pass 6 20 12 = true := by decide +kernel
private theorem step667 : Fast.pass 6 21 12 = true := by decide +kernel
private theorem step668 : Fast.pass 6 14 13 = true := by decide +kernel
private theorem step669 : Fast.pass 6 13 15 = true := by decide +kernel
private theorem step670 : Fast.pass 6 16 13 = true := by decide +kernel
private theorem step671 : Fast.pass 6 13 17 = true := by decide +kernel

theorem run23 : Run 644 28 :=
  fun k => by
    fin_cases k
    · exact step644
    · exact step645
    · exact step646
    · exact step647
    · exact step648
    · exact step649
    · exact step650
    · exact step651
    · exact step652
    · exact step653
    · exact step654
    · exact step655
    · exact step656
    · exact step657
    · exact step658
    · exact step659
    · exact step660
    · exact step661
    · exact step662
    · exact step663
    · exact step664
    · exact step665
    · exact step666
    · exact step667
    · exact step668
    · exact step669
    · exact step670
    · exact step671

end T22.Labelled.Fold
