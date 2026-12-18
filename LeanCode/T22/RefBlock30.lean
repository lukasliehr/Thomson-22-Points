import T22.RefRun

namespace T22.Labelled.Fold
set_option maxHeartbeats 20000000
set_option maxRecDepth 52000
set_option Elab.async false

private theorem step840 : Fast.pass 11 16 15 = true := by decide +kernel
private theorem step841 : Fast.pass 17 15 11 = true := by decide +kernel
private theorem step842 : Fast.pass 11 18 15 = true := by decide +kernel
private theorem step843 : Fast.pass 11 19 15 = true := by decide +kernel
private theorem step844 : Fast.pass 11 20 15 = true := by decide +kernel
private theorem step845 : Fast.pass 11 21 15 = true := by decide +kernel
private theorem step846 : Fast.pass 11 16 17 = true := by decide +kernel
private theorem step847 : Fast.pass 11 16 18 = true := by decide +kernel
private theorem step848 : Fast.pass 11 19 16 = true := by decide +kernel
private theorem step849 : Fast.pass 11 16 20 = true := by decide +kernel
private theorem step850 : Fast.pass 17 18 11 = true := by decide +kernel
private theorem step851 : Fast.pass 11 19 17 = true := by decide +kernel
private theorem step852 : Fast.pass 11 20 17 = true := by decide +kernel
private theorem step853 : Fast.pass 11 21 17 = true := by decide +kernel
private theorem step854 : Fast.pass 11 19 18 = true := by decide +kernel
private theorem step855 : Fast.pass 11 18 20 = true := by decide +kernel
private theorem step856 : Fast.pass 11 21 18 = true := by decide +kernel
private theorem step857 : Fast.pass 11 19 20 = true := by decide +kernel
private theorem step858 : Fast.pass 11 19 21 = true := by decide +kernel
private theorem step859 : Fast.pass 11 21 20 = true := by decide +kernel
private theorem step860 : Fast.pass 17 18 12 = true := by decide +kernel
private theorem step861 : Fast.pass 17 12 20 = true := by decide +kernel
private theorem step862 : Fast.pass 12 20 21 = true := by decide +kernel
private theorem step863 : Fast.pass 16 13 18 = true := by decide +kernel
private theorem step864 : Fast.pass 16 13 20 = true := by decide +kernel
private theorem step865 : Fast.pass 17 18 13 = true := by decide +kernel
private theorem step866 : Fast.pass 17 13 20 = true := by decide +kernel
private theorem step867 : Fast.pass 18 13 20 = true := by decide +kernel

theorem run30 : Run 840 28 :=
  fun k => by
    fin_cases k
    · exact step840
    · exact step841
    · exact step842
    · exact step843
    · exact step844
    · exact step845
    · exact step846
    · exact step847
    · exact step848
    · exact step849
    · exact step850
    · exact step851
    · exact step852
    · exact step853
    · exact step854
    · exact step855
    · exact step856
    · exact step857
    · exact step858
    · exact step859
    · exact step860
    · exact step861
    · exact step862
    · exact step863
    · exact step864
    · exact step865
    · exact step866
    · exact step867

end T22.Labelled.Fold
