import T22.RefRun

namespace T22.Labelled.Fold
set_option maxHeartbeats 20000000
set_option maxRecDepth 52000
set_option Elab.async false

private theorem step28 : Fast.pass 0 2 11 = true := by decide +kernel
private theorem step29 : Fast.pass 0 2 12 = true := by decide +kernel
private theorem step30 : Fast.pass 0 2 13 = true := by decide +kernel
private theorem step31 : Fast.pass 0 14 2 = true := by decide +kernel
private theorem step32 : Fast.pass 0 2 15 = true := by decide +kernel
private theorem step33 : Fast.pass 0 16 2 = true := by decide +kernel
private theorem step34 : Fast.pass 0 2 17 = true := by decide +kernel
private theorem step35 : Fast.pass 0 2 18 = true := by decide +kernel
private theorem step36 : Fast.pass 0 2 19 = true := by decide +kernel
private theorem step37 : Fast.pass 0 2 20 = true := by decide +kernel
private theorem step38 : Fast.pass 0 2 21 = true := by decide +kernel
private theorem step39 : Fast.pass 0 4 3 = true := by decide +kernel
private theorem step40 : Fast.pass 0 3 5 = true := by decide +kernel
private theorem step41 : Fast.pass 0 3 6 = true := by decide +kernel
private theorem step42 : Fast.pass 0 3 7 = true := by decide +kernel
private theorem step43 : Fast.pass 3 0 8 = true := by decide +kernel
private theorem step44 : Fast.pass 0 3 9 = true := by decide +kernel
private theorem step45 : Fast.pass 0 3 10 = true := by decide +kernel
private theorem step46 : Fast.pass 0 3 11 = true := by decide +kernel
private theorem step47 : Fast.pass 3 12 0 = true := by decide +kernel
private theorem step48 : Fast.pass 0 3 13 = true := by decide +kernel
private theorem step49 : Fast.pass 0 14 3 = true := by decide +kernel
private theorem step50 : Fast.pass 3 15 0 = true := by decide +kernel
private theorem step51 : Fast.pass 0 16 3 = true := by decide +kernel
private theorem step52 : Fast.pass 0 3 17 = true := by decide +kernel
private theorem step53 : Fast.pass 3 0 18 = true := by decide +kernel
private theorem step54 : Fast.pass 3 19 0 = true := by decide +kernel
private theorem step55 : Fast.pass 3 0 20 = true := by decide +kernel

theorem run01 : Run 28 28 :=
  fun k => by
    fin_cases k
    · exact step28
    · exact step29
    · exact step30
    · exact step31
    · exact step32
    · exact step33
    · exact step34
    · exact step35
    · exact step36
    · exact step37
    · exact step38
    · exact step39
    · exact step40
    · exact step41
    · exact step42
    · exact step43
    · exact step44
    · exact step45
    · exact step46
    · exact step47
    · exact step48
    · exact step49
    · exact step50
    · exact step51
    · exact step52
    · exact step53
    · exact step54
    · exact step55

end T22.Labelled.Fold
