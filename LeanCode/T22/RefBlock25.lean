import T22.RefRun

namespace T22.Labelled.Fold
set_option maxHeartbeats 20000000
set_option maxRecDepth 52000
set_option Elab.async false

private theorem step700 : Fast.pass 7 9 15 = true := by decide +kernel
private theorem step701 : Fast.pass 17 9 7 = true := by decide +kernel
private theorem step702 : Fast.pass 7 9 20 = true := by decide +kernel
private theorem step703 : Fast.pass 7 10 12 = true := by decide +kernel
private theorem step704 : Fast.pass 7 10 14 = true := by decide +kernel
private theorem step705 : Fast.pass 7 10 15 = true := by decide +kernel
private theorem step706 : Fast.pass 7 10 16 = true := by decide +kernel
private theorem step707 : Fast.pass 7 10 18 = true := by decide +kernel
private theorem step708 : Fast.pass 7 10 20 = true := by decide +kernel
private theorem step709 : Fast.pass 7 10 21 = true := by decide +kernel
private theorem step710 : Fast.pass 7 11 13 = true := by decide +kernel
private theorem step711 : Fast.pass 7 15 11 = true := by decide +kernel
private theorem step712 : Fast.pass 7 17 11 = true := by decide +kernel
private theorem step713 : Fast.pass 7 18 11 = true := by decide +kernel
private theorem step714 : Fast.pass 11 19 7 = true := by decide +kernel
private theorem step715 : Fast.pass 11 20 7 = true := by decide +kernel
private theorem step716 : Fast.pass 7 12 17 = true := by decide +kernel
private theorem step717 : Fast.pass 7 12 18 = true := by decide +kernel
private theorem step718 : Fast.pass 7 12 20 = true := by decide +kernel
private theorem step719 : Fast.pass 7 12 21 = true := by decide +kernel
private theorem step720 : Fast.pass 7 18 13 = true := by decide +kernel
private theorem step721 : Fast.pass 7 13 20 = true := by decide +kernel
private theorem step722 : Fast.pass 7 21 13 = true := by decide +kernel
private theorem step723 : Fast.pass 7 16 14 = true := by decide +kernel
private theorem step724 : Fast.pass 17 7 14 = true := by decide +kernel
private theorem step725 : Fast.pass 7 18 14 = true := by decide +kernel
private theorem step726 : Fast.pass 7 20 14 = true := by decide +kernel
private theorem step727 : Fast.pass 7 18 15 = true := by decide +kernel

theorem run25 : Run 700 28 :=
  fun k => by
    fin_cases k
    · exact step700
    · exact step701
    · exact step702
    · exact step703
    · exact step704
    · exact step705
    · exact step706
    · exact step707
    · exact step708
    · exact step709
    · exact step710
    · exact step711
    · exact step712
    · exact step713
    · exact step714
    · exact step715
    · exact step716
    · exact step717
    · exact step718
    · exact step719
    · exact step720
    · exact step721
    · exact step722
    · exact step723
    · exact step724
    · exact step725
    · exact step726
    · exact step727

end T22.Labelled.Fold
