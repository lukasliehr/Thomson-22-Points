import T22.RefRun

namespace T22.Labelled.Fold
set_option maxHeartbeats 20000000
set_option maxRecDepth 52000
set_option Elab.async false

private theorem step112 : Fast.pass 0 15 7 = true := by decide +kernel
private theorem step113 : Fast.pass 0 16 7 = true := by decide +kernel
private theorem step114 : Fast.pass 7 17 0 = true := by decide +kernel
private theorem step115 : Fast.pass 7 18 0 = true := by decide +kernel
private theorem step116 : Fast.pass 0 19 7 = true := by decide +kernel
private theorem step117 : Fast.pass 0 7 20 = true := by decide +kernel
private theorem step118 : Fast.pass 0 8 9 = true := by decide +kernel
private theorem step119 : Fast.pass 0 8 10 = true := by decide +kernel
private theorem step120 : Fast.pass 0 11 8 = true := by decide +kernel
private theorem step121 : Fast.pass 0 12 8 = true := by decide +kernel
private theorem step122 : Fast.pass 0 13 8 = true := by decide +kernel
private theorem step123 : Fast.pass 0 14 8 = true := by decide +kernel
private theorem step124 : Fast.pass 0 15 8 = true := by decide +kernel
private theorem step125 : Fast.pass 0 16 8 = true := by decide +kernel
private theorem step126 : Fast.pass 0 17 8 = true := by decide +kernel
private theorem step127 : Fast.pass 0 8 18 = true := by decide +kernel
private theorem step128 : Fast.pass 0 19 8 = true := by decide +kernel
private theorem step129 : Fast.pass 0 8 20 = true := by decide +kernel
private theorem step130 : Fast.pass 0 8 21 = true := by decide +kernel
private theorem step131 : Fast.pass 0 9 10 = true := by decide +kernel
private theorem step132 : Fast.pass 11 9 0 = true := by decide +kernel
private theorem step133 : Fast.pass 0 12 9 = true := by decide +kernel
private theorem step134 : Fast.pass 0 13 9 = true := by decide +kernel
private theorem step135 : Fast.pass 0 14 9 = true := by decide +kernel
private theorem step136 : Fast.pass 0 15 9 = true := by decide +kernel
private theorem step137 : Fast.pass 0 16 9 = true := by decide +kernel
private theorem step138 : Fast.pass 17 9 0 = true := by decide +kernel
private theorem step139 : Fast.pass 0 9 18 = true := by decide +kernel

theorem run04 : Run 112 28 :=
  fun k => by
    fin_cases k
    · exact step112
    · exact step113
    · exact step114
    · exact step115
    · exact step116
    · exact step117
    · exact step118
    · exact step119
    · exact step120
    · exact step121
    · exact step122
    · exact step123
    · exact step124
    · exact step125
    · exact step126
    · exact step127
    · exact step128
    · exact step129
    · exact step130
    · exact step131
    · exact step132
    · exact step133
    · exact step134
    · exact step135
    · exact step136
    · exact step137
    · exact step138
    · exact step139

end T22.Labelled.Fold
