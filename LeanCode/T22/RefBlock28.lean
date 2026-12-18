import T22.RefRun

namespace T22.Labelled.Fold
set_option maxHeartbeats 20000000
set_option maxRecDepth 52000
set_option Elab.async false

private theorem step784 : Fast.pass 11 9 19 = true := by decide +kernel
private theorem step785 : Fast.pass 11 9 20 = true := by decide +kernel
private theorem step786 : Fast.pass 11 9 21 = true := by decide +kernel
private theorem step787 : Fast.pass 12 9 21 = true := by decide +kernel
private theorem step788 : Fast.pass 18 9 13 = true := by decide +kernel
private theorem step789 : Fast.pass 9 20 13 = true := by decide +kernel
private theorem step790 : Fast.pass 9 21 13 = true := by decide +kernel
private theorem step791 : Fast.pass 21 9 14 = true := by decide +kernel
private theorem step792 : Fast.pass 9 20 15 = true := by decide +kernel
private theorem step793 : Fast.pass 21 15 9 = true := by decide +kernel
private theorem step794 : Fast.pass 9 16 18 = true := by decide +kernel
private theorem step795 : Fast.pass 9 16 20 = true := by decide +kernel
private theorem step796 : Fast.pass 9 16 21 = true := by decide +kernel
private theorem step797 : Fast.pass 17 9 18 = true := by decide +kernel
private theorem step798 : Fast.pass 17 9 20 = true := by decide +kernel
private theorem step799 : Fast.pass 17 9 21 = true := by decide +kernel
private theorem step800 : Fast.pass 18 19 9 = true := by decide +kernel
private theorem step801 : Fast.pass 9 21 18 = true := by decide +kernel
private theorem step802 : Fast.pass 9 20 19 = true := by decide +kernel
private theorem step803 : Fast.pass 9 21 20 = true := by decide +kernel
private theorem step804 : Fast.pass 11 10 13 = true := by decide +kernel
private theorem step805 : Fast.pass 11 14 10 = true := by decide +kernel
private theorem step806 : Fast.pass 11 10 15 = true := by decide +kernel
private theorem step807 : Fast.pass 11 16 10 = true := by decide +kernel
private theorem step808 : Fast.pass 11 10 17 = true := by decide +kernel
private theorem step809 : Fast.pass 11 18 10 = true := by decide +kernel
private theorem step810 : Fast.pass 11 19 10 = true := by decide +kernel
private theorem step811 : Fast.pass 11 10 20 = true := by decide +kernel

theorem run28 : Run 784 28 :=
  fun k => by
    fin_cases k
    · exact step784
    · exact step785
    · exact step786
    · exact step787
    · exact step788
    · exact step789
    · exact step790
    · exact step791
    · exact step792
    · exact step793
    · exact step794
    · exact step795
    · exact step796
    · exact step797
    · exact step798
    · exact step799
    · exact step800
    · exact step801
    · exact step802
    · exact step803
    · exact step804
    · exact step805
    · exact step806
    · exact step807
    · exact step808
    · exact step809
    · exact step810
    · exact step811

end T22.Labelled.Fold
