import T22.RefRun

namespace T22.Labelled.Fold
set_option maxHeartbeats 20000000
set_option maxRecDepth 52000
set_option Elab.async false

private theorem step868 : Fast.pass 21 20 13 = true := by decide +kernel
private theorem step869 : Fast.pass 17 18 14 = true := by decide +kernel
private theorem step870 : Fast.pass 17 20 14 = true := by decide +kernel
private theorem step871 : Fast.pass 14 18 21 = true := by decide +kernel
private theorem step872 : Fast.pass 14 20 21 = true := by decide +kernel
private theorem step873 : Fast.pass 17 15 18 = true := by decide +kernel
private theorem step874 : Fast.pass 17 15 20 = true := by decide +kernel
private theorem step875 : Fast.pass 21 15 18 = true := by decide +kernel
private theorem step876 : Fast.pass 21 15 20 = true := by decide +kernel
private theorem step877 : Fast.pass 17 18 16 = true := by decide +kernel
private theorem step878 : Fast.pass 17 20 16 = true := by decide +kernel
private theorem step879 : Fast.pass 16 21 20 = true := by decide +kernel
private theorem step880 : Fast.pass 17 18 19 = true := by decide +kernel
private theorem step881 : Fast.pass 17 18 20 = true := by decide +kernel
private theorem step882 : Fast.pass 17 18 21 = true := by decide +kernel
private theorem step883 : Fast.pass 17 20 19 = true := by decide +kernel
private theorem step884 : Fast.pass 17 21 20 = true := by decide +kernel
private theorem step885 : Fast.pass 18 20 21 = true := by decide +kernel
private theorem step886 : Fast.pass 19 20 21 = true := by decide +kernel

theorem run31 : Run 868 19 :=
  fun k => by
    fin_cases k
    · exact step868
    · exact step869
    · exact step870
    · exact step871
    · exact step872
    · exact step873
    · exact step874
    · exact step875
    · exact step876
    · exact step877
    · exact step878
    · exact step879
    · exact step880
    · exact step881
    · exact step882
    · exact step883
    · exact step884
    · exact step885
    · exact step886

end T22.Labelled.Fold
