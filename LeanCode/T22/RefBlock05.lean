import T22.RefRun

namespace T22.Labelled.Fold
set_option maxHeartbeats 20000000
set_option maxRecDepth 52000
set_option Elab.async false

private theorem step140 : Fast.pass 0 19 9 = true := by decide +kernel
private theorem step141 : Fast.pass 0 20 9 = true := by decide +kernel
private theorem step142 : Fast.pass 0 9 21 = true := by decide +kernel
private theorem step143 : Fast.pass 11 10 0 = true := by decide +kernel
private theorem step144 : Fast.pass 0 12 10 = true := by decide +kernel
private theorem step145 : Fast.pass 0 13 10 = true := by decide +kernel
private theorem step146 : Fast.pass 0 14 10 = true := by decide +kernel
private theorem step147 : Fast.pass 0 15 10 = true := by decide +kernel
private theorem step148 : Fast.pass 0 16 10 = true := by decide +kernel
private theorem step149 : Fast.pass 17 10 0 = true := by decide +kernel
private theorem step150 : Fast.pass 0 10 18 = true := by decide +kernel
private theorem step151 : Fast.pass 0 19 10 = true := by decide +kernel
private theorem step152 : Fast.pass 0 20 10 = true := by decide +kernel
private theorem step153 : Fast.pass 0 10 21 = true := by decide +kernel
private theorem step154 : Fast.pass 0 12 11 = true := by decide +kernel
private theorem step155 : Fast.pass 0 13 11 = true := by decide +kernel
private theorem step156 : Fast.pass 0 14 11 = true := by decide +kernel
private theorem step157 : Fast.pass 0 15 11 = true := by decide +kernel
private theorem step158 : Fast.pass 0 16 11 = true := by decide +kernel
private theorem step159 : Fast.pass 0 11 17 = true := by decide +kernel
private theorem step160 : Fast.pass 11 18 0 = true := by decide +kernel
private theorem step161 : Fast.pass 11 19 0 = true := by decide +kernel
private theorem step162 : Fast.pass 11 20 0 = true := by decide +kernel
private theorem step163 : Fast.pass 11 21 0 = true := by decide +kernel
private theorem step164 : Fast.pass 0 12 13 = true := by decide +kernel
private theorem step165 : Fast.pass 0 14 12 = true := by decide +kernel
private theorem step166 : Fast.pass 0 15 12 = true := by decide +kernel
private theorem step167 : Fast.pass 0 16 12 = true := by decide +kernel

theorem run05 : Run 140 28 :=
  fun k => by
    fin_cases k
    · exact step140
    · exact step141
    · exact step142
    · exact step143
    · exact step144
    · exact step145
    · exact step146
    · exact step147
    · exact step148
    · exact step149
    · exact step150
    · exact step151
    · exact step152
    · exact step153
    · exact step154
    · exact step155
    · exact step156
    · exact step157
    · exact step158
    · exact step159
    · exact step160
    · exact step161
    · exact step162
    · exact step163
    · exact step164
    · exact step165
    · exact step166
    · exact step167

end T22.Labelled.Fold
