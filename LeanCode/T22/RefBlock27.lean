import T22.RefRun

namespace T22.Labelled.Fold
set_option maxHeartbeats 20000000
set_option maxRecDepth 52000
set_option Elab.async false

private theorem step756 : Fast.pass 11 18 8 = true := by decide +kernel
private theorem step757 : Fast.pass 11 19 8 = true := by decide +kernel
private theorem step758 : Fast.pass 11 20 8 = true := by decide +kernel
private theorem step759 : Fast.pass 11 21 8 = true := by decide +kernel
private theorem step760 : Fast.pass 18 12 8 = true := by decide +kernel
private theorem step761 : Fast.pass 12 8 20 = true := by decide +kernel
private theorem step762 : Fast.pass 18 13 8 = true := by decide +kernel
private theorem step763 : Fast.pass 8 13 20 = true := by decide +kernel
private theorem step764 : Fast.pass 14 18 8 = true := by decide +kernel
private theorem step765 : Fast.pass 15 8 18 = true := by decide +kernel
private theorem step766 : Fast.pass 17 8 16 = true := by decide +kernel
private theorem step767 : Fast.pass 16 8 18 = true := by decide +kernel
private theorem step768 : Fast.pass 17 18 8 = true := by decide +kernel
private theorem step769 : Fast.pass 17 8 19 = true := by decide +kernel
private theorem step770 : Fast.pass 17 20 8 = true := by decide +kernel
private theorem step771 : Fast.pass 18 19 8 = true := by decide +kernel
private theorem step772 : Fast.pass 18 20 8 = true := by decide +kernel
private theorem step773 : Fast.pass 21 8 18 = true := by decide +kernel
private theorem step774 : Fast.pass 19 20 8 = true := by decide +kernel
private theorem step775 : Fast.pass 21 20 8 = true := by decide +kernel
private theorem step776 : Fast.pass 10 13 9 = true := by decide +kernel
private theorem step777 : Fast.pass 10 14 9 = true := by decide +kernel
private theorem step778 : Fast.pass 21 10 9 = true := by decide +kernel
private theorem step779 : Fast.pass 11 9 13 = true := by decide +kernel
private theorem step780 : Fast.pass 11 9 14 = true := by decide +kernel
private theorem step781 : Fast.pass 11 9 15 = true := by decide +kernel
private theorem step782 : Fast.pass 11 9 16 = true := by decide +kernel
private theorem step783 : Fast.pass 11 9 17 = true := by decide +kernel

theorem run27 : Run 756 28 :=
  fun k => by
    fin_cases k
    · exact step756
    · exact step757
    · exact step758
    · exact step759
    · exact step760
    · exact step761
    · exact step762
    · exact step763
    · exact step764
    · exact step765
    · exact step766
    · exact step767
    · exact step768
    · exact step769
    · exact step770
    · exact step771
    · exact step772
    · exact step773
    · exact step774
    · exact step775
    · exact step776
    · exact step777
    · exact step778
    · exact step779
    · exact step780
    · exact step781
    · exact step782
    · exact step783

end T22.Labelled.Fold
