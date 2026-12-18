import T22.RefRun

namespace T22.Labelled.Fold
set_option maxHeartbeats 20000000
set_option maxRecDepth 52000
set_option Elab.async false

private theorem step812 : Fast.pass 11 21 10 = true := by decide +kernel
private theorem step813 : Fast.pass 15 10 12 = true := by decide +kernel
private theorem step814 : Fast.pass 18 10 13 = true := by decide +kernel
private theorem step815 : Fast.pass 10 13 20 = true := by decide +kernel
private theorem step816 : Fast.pass 10 14 18 = true := by decide +kernel
private theorem step817 : Fast.pass 10 14 21 = true := by decide +kernel
private theorem step818 : Fast.pass 17 10 20 = true := by decide +kernel
private theorem step819 : Fast.pass 10 18 21 = true := by decide +kernel
private theorem step820 : Fast.pass 21 10 20 = true := by decide +kernel
private theorem step821 : Fast.pass 11 14 12 = true := by decide +kernel
private theorem step822 : Fast.pass 11 12 15 = true := by decide +kernel
private theorem step823 : Fast.pass 11 16 12 = true := by decide +kernel
private theorem step824 : Fast.pass 17 12 11 = true := by decide +kernel
private theorem step825 : Fast.pass 11 19 12 = true := by decide +kernel
private theorem step826 : Fast.pass 11 20 12 = true := by decide +kernel
private theorem step827 : Fast.pass 11 21 12 = true := by decide +kernel
private theorem step828 : Fast.pass 11 14 13 = true := by decide +kernel
private theorem step829 : Fast.pass 11 13 15 = true := by decide +kernel
private theorem step830 : Fast.pass 11 16 13 = true := by decide +kernel
private theorem step831 : Fast.pass 17 13 11 = true := by decide +kernel
private theorem step832 : Fast.pass 11 18 13 = true := by decide +kernel
private theorem step833 : Fast.pass 11 19 13 = true := by decide +kernel
private theorem step834 : Fast.pass 11 20 13 = true := by decide +kernel
private theorem step835 : Fast.pass 11 21 13 = true := by decide +kernel
private theorem step836 : Fast.pass 11 14 15 = true := by decide +kernel
private theorem step837 : Fast.pass 11 14 17 = true := by decide +kernel
private theorem step838 : Fast.pass 11 14 18 = true := by decide +kernel
private theorem step839 : Fast.pass 11 14 20 = true := by decide +kernel

theorem run29 : Run 812 28 :=
  fun k => by
    fin_cases k
    · exact step812
    · exact step813
    · exact step814
    · exact step815
    · exact step816
    · exact step817
    · exact step818
    · exact step819
    · exact step820
    · exact step821
    · exact step822
    · exact step823
    · exact step824
    · exact step825
    · exact step826
    · exact step827
    · exact step828
    · exact step829
    · exact step830
    · exact step831
    · exact step832
    · exact step833
    · exact step834
    · exact step835
    · exact step836
    · exact step837
    · exact step838
    · exact step839

end T22.Labelled.Fold
