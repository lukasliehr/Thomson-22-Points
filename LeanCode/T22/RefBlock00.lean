import T22.RefRun

namespace T22.Labelled.Fold
set_option maxHeartbeats 20000000
set_option maxRecDepth 52000
set_option Elab.async false

private theorem step0 : Fast.pass 0 1 2 = true := by decide +kernel
private theorem step1 : Fast.pass 0 1 3 = true := by decide +kernel
private theorem step2 : Fast.pass 0 1 4 = true := by decide +kernel
private theorem step3 : Fast.pass 0 1 5 = true := by decide +kernel
private theorem step4 : Fast.pass 0 1 6 = true := by decide +kernel
private theorem step5 : Fast.pass 0 1 7 = true := by decide +kernel
private theorem step6 : Fast.pass 0 1 8 = true := by decide +kernel
private theorem step7 : Fast.pass 0 1 9 = true := by decide +kernel
private theorem step8 : Fast.pass 0 1 10 = true := by decide +kernel
private theorem step9 : Fast.pass 0 1 11 = true := by decide +kernel
private theorem step10 : Fast.pass 0 1 12 = true := by decide +kernel
private theorem step11 : Fast.pass 0 1 13 = true := by decide +kernel
private theorem step12 : Fast.pass 0 1 14 = true := by decide +kernel
private theorem step13 : Fast.pass 0 1 15 = true := by decide +kernel
private theorem step14 : Fast.pass 0 1 16 = true := by decide +kernel
private theorem step15 : Fast.pass 0 1 17 = true := by decide +kernel
private theorem step16 : Fast.pass 0 1 18 = true := by decide +kernel
private theorem step17 : Fast.pass 0 1 19 = true := by decide +kernel
private theorem step18 : Fast.pass 0 1 20 = true := by decide +kernel
private theorem step19 : Fast.pass 0 1 21 = true := by decide +kernel
private theorem step20 : Fast.pass 3 2 0 = true := by decide +kernel
private theorem step21 : Fast.pass 0 4 2 = true := by decide +kernel
private theorem step22 : Fast.pass 0 2 5 = true := by decide +kernel
private theorem step23 : Fast.pass 6 2 0 = true := by decide +kernel
private theorem step24 : Fast.pass 0 2 7 = true := by decide +kernel
private theorem step25 : Fast.pass 0 2 8 = true := by decide +kernel
private theorem step26 : Fast.pass 0 2 9 = true := by decide +kernel
private theorem step27 : Fast.pass 0 2 10 = true := by decide +kernel

theorem run00 : Run 0 28 :=
  fun k => by
    fin_cases k
    · exact step0
    · exact step1
    · exact step2
    · exact step3
    · exact step4
    · exact step5
    · exact step6
    · exact step7
    · exact step8
    · exact step9
    · exact step10
    · exact step11
    · exact step12
    · exact step13
    · exact step14
    · exact step15
    · exact step16
    · exact step17
    · exact step18
    · exact step19
    · exact step20
    · exact step21
    · exact step22
    · exact step23
    · exact step24
    · exact step25
    · exact step26
    · exact step27

end T22.Labelled.Fold
