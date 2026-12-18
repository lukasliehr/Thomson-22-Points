import T22.RefRun

namespace T22.Labelled.Fold
set_option maxHeartbeats 20000000
set_option maxRecDepth 52000
set_option Elab.async false

private theorem step728 : Fast.pass 7 15 20 = true := by decide +kernel
private theorem step729 : Fast.pass 7 18 16 = true := by decide +kernel
private theorem step730 : Fast.pass 17 18 7 = true := by decide +kernel
private theorem step731 : Fast.pass 17 7 20 = true := by decide +kernel
private theorem step732 : Fast.pass 7 21 17 = true := by decide +kernel
private theorem step733 : Fast.pass 7 18 19 = true := by decide +kernel
private theorem step734 : Fast.pass 7 18 20 = true := by decide +kernel
private theorem step735 : Fast.pass 7 21 18 = true := by decide +kernel
private theorem step736 : Fast.pass 7 20 19 = true := by decide +kernel
private theorem step737 : Fast.pass 7 21 20 = true := by decide +kernel
private theorem step738 : Fast.pass 11 9 8 = true := by decide +kernel
private theorem step739 : Fast.pass 12 9 8 = true := by decide +kernel
private theorem step740 : Fast.pass 9 13 8 = true := by decide +kernel
private theorem step741 : Fast.pass 14 9 8 = true := by decide +kernel
private theorem step742 : Fast.pass 15 8 9 = true := by decide +kernel
private theorem step743 : Fast.pass 9 16 8 = true := by decide +kernel
private theorem step744 : Fast.pass 17 9 8 = true := by decide +kernel
private theorem step745 : Fast.pass 18 9 8 = true := by decide +kernel
private theorem step746 : Fast.pass 21 9 8 = true := by decide +kernel
private theorem step747 : Fast.pass 11 10 8 = true := by decide +kernel
private theorem step748 : Fast.pass 10 8 12 = true := by decide +kernel
private theorem step749 : Fast.pass 10 8 13 = true := by decide +kernel
private theorem step750 : Fast.pass 10 18 8 = true := by decide +kernel
private theorem step751 : Fast.pass 11 13 8 = true := by decide +kernel
private theorem step752 : Fast.pass 11 14 8 = true := by decide +kernel
private theorem step753 : Fast.pass 11 8 15 = true := by decide +kernel
private theorem step754 : Fast.pass 11 16 8 = true := by decide +kernel
private theorem step755 : Fast.pass 11 17 8 = true := by decide +kernel

theorem run26 : Run 728 28 :=
  fun k => by
    fin_cases k
    · exact step728
    · exact step729
    · exact step730
    · exact step731
    · exact step732
    · exact step733
    · exact step734
    · exact step735
    · exact step736
    · exact step737
    · exact step738
    · exact step739
    · exact step740
    · exact step741
    · exact step742
    · exact step743
    · exact step744
    · exact step745
    · exact step746
    · exact step747
    · exact step748
    · exact step749
    · exact step750
    · exact step751
    · exact step752
    · exact step753
    · exact step754
    · exact step755

end T22.Labelled.Fold
