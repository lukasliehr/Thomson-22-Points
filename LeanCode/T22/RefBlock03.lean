import T22.RefRun

namespace T22.Labelled.Fold
set_option maxHeartbeats 20000000
set_option maxRecDepth 52000
set_option Elab.async false

private theorem step84 : Fast.pass 0 16 5 = true := by decide +kernel
private theorem step85 : Fast.pass 0 5 17 = true := by decide +kernel
private theorem step86 : Fast.pass 0 5 18 = true := by decide +kernel
private theorem step87 : Fast.pass 0 19 5 = true := by decide +kernel
private theorem step88 : Fast.pass 0 5 20 = true := by decide +kernel
private theorem step89 : Fast.pass 0 5 21 = true := by decide +kernel
private theorem step90 : Fast.pass 0 6 7 = true := by decide +kernel
private theorem step91 : Fast.pass 6 8 0 = true := by decide +kernel
private theorem step92 : Fast.pass 6 9 0 = true := by decide +kernel
private theorem step93 : Fast.pass 6 10 0 = true := by decide +kernel
private theorem step94 : Fast.pass 6 11 0 = true := by decide +kernel
private theorem step95 : Fast.pass 0 12 6 = true := by decide +kernel
private theorem step96 : Fast.pass 0 13 6 = true := by decide +kernel
private theorem step97 : Fast.pass 0 14 6 = true := by decide +kernel
private theorem step98 : Fast.pass 0 15 6 = true := by decide +kernel
private theorem step99 : Fast.pass 0 16 6 = true := by decide +kernel
private theorem step100 : Fast.pass 0 6 17 = true := by decide +kernel
private theorem step101 : Fast.pass 6 18 0 = true := by decide +kernel
private theorem step102 : Fast.pass 0 19 6 = true := by decide +kernel
private theorem step103 : Fast.pass 0 6 20 = true := by decide +kernel
private theorem step104 : Fast.pass 6 21 0 = true := by decide +kernel
private theorem step105 : Fast.pass 7 8 0 = true := by decide +kernel
private theorem step106 : Fast.pass 7 9 0 = true := by decide +kernel
private theorem step107 : Fast.pass 7 10 0 = true := by decide +kernel
private theorem step108 : Fast.pass 0 11 7 = true := by decide +kernel
private theorem step109 : Fast.pass 7 12 0 = true := by decide +kernel
private theorem step110 : Fast.pass 0 13 7 = true := by decide +kernel
private theorem step111 : Fast.pass 0 14 7 = true := by decide +kernel

theorem run03 : Run 84 28 :=
  fun k => by
    fin_cases k
    · exact step84
    · exact step85
    · exact step86
    · exact step87
    · exact step88
    · exact step89
    · exact step90
    · exact step91
    · exact step92
    · exact step93
    · exact step94
    · exact step95
    · exact step96
    · exact step97
    · exact step98
    · exact step99
    · exact step100
    · exact step101
    · exact step102
    · exact step103
    · exact step104
    · exact step105
    · exact step106
    · exact step107
    · exact step108
    · exact step109
    · exact step110
    · exact step111

end T22.Labelled.Fold
