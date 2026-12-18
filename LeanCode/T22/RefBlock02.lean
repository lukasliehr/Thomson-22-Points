import T22.RefRun

namespace T22.Labelled.Fold
set_option maxHeartbeats 20000000
set_option maxRecDepth 52000
set_option Elab.async false

private theorem step56 : Fast.pass 3 0 21 = true := by decide +kernel
private theorem step57 : Fast.pass 0 4 5 = true := by decide +kernel
private theorem step58 : Fast.pass 0 4 6 = true := by decide +kernel
private theorem step59 : Fast.pass 0 4 7 = true := by decide +kernel
private theorem step60 : Fast.pass 0 4 8 = true := by decide +kernel
private theorem step61 : Fast.pass 0 4 9 = true := by decide +kernel
private theorem step62 : Fast.pass 0 4 10 = true := by decide +kernel
private theorem step63 : Fast.pass 0 4 11 = true := by decide +kernel
private theorem step64 : Fast.pass 0 4 12 = true := by decide +kernel
private theorem step65 : Fast.pass 0 4 13 = true := by decide +kernel
private theorem step66 : Fast.pass 0 4 14 = true := by decide +kernel
private theorem step67 : Fast.pass 0 4 15 = true := by decide +kernel
private theorem step68 : Fast.pass 0 4 16 = true := by decide +kernel
private theorem step69 : Fast.pass 0 4 17 = true := by decide +kernel
private theorem step70 : Fast.pass 0 4 18 = true := by decide +kernel
private theorem step71 : Fast.pass 0 4 19 = true := by decide +kernel
private theorem step72 : Fast.pass 0 4 20 = true := by decide +kernel
private theorem step73 : Fast.pass 0 4 21 = true := by decide +kernel
private theorem step74 : Fast.pass 0 5 6 = true := by decide +kernel
private theorem step75 : Fast.pass 0 5 7 = true := by decide +kernel
private theorem step76 : Fast.pass 0 5 8 = true := by decide +kernel
private theorem step77 : Fast.pass 0 5 9 = true := by decide +kernel
private theorem step78 : Fast.pass 0 5 10 = true := by decide +kernel
private theorem step79 : Fast.pass 0 5 11 = true := by decide +kernel
private theorem step80 : Fast.pass 0 12 5 = true := by decide +kernel
private theorem step81 : Fast.pass 0 5 13 = true := by decide +kernel
private theorem step82 : Fast.pass 0 14 5 = true := by decide +kernel
private theorem step83 : Fast.pass 0 15 5 = true := by decide +kernel

theorem run02 : Run 56 28 :=
  fun k => by
    fin_cases k
    · exact step56
    · exact step57
    · exact step58
    · exact step59
    · exact step60
    · exact step61
    · exact step62
    · exact step63
    · exact step64
    · exact step65
    · exact step66
    · exact step67
    · exact step68
    · exact step69
    · exact step70
    · exact step71
    · exact step72
    · exact step73
    · exact step74
    · exact step75
    · exact step76
    · exact step77
    · exact step78
    · exact step79
    · exact step80
    · exact step81
    · exact step82
    · exact step83

end T22.Labelled.Fold
