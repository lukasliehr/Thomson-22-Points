import T22.RefRun

namespace T22.Labelled.Fold
set_option maxHeartbeats 20000000
set_option maxRecDepth 52000
set_option Elab.async false

private theorem step196 : Fast.pass 0 16 19 = true := by decide +kernel
private theorem step197 : Fast.pass 0 16 20 = true := by decide +kernel
private theorem step198 : Fast.pass 0 16 21 = true := by decide +kernel
private theorem step199 : Fast.pass 17 18 0 = true := by decide +kernel
private theorem step200 : Fast.pass 0 19 17 = true := by decide +kernel
private theorem step201 : Fast.pass 17 20 0 = true := by decide +kernel
private theorem step202 : Fast.pass 17 21 0 = true := by decide +kernel
private theorem step203 : Fast.pass 0 19 18 = true := by decide +kernel
private theorem step204 : Fast.pass 0 20 18 = true := by decide +kernel
private theorem step205 : Fast.pass 0 18 21 = true := by decide +kernel
private theorem step206 : Fast.pass 0 19 20 = true := by decide +kernel
private theorem step207 : Fast.pass 0 19 21 = true := by decide +kernel
private theorem step208 : Fast.pass 0 20 21 = true := by decide +kernel
private theorem step209 : Fast.pass 1 2 4 = true := by decide +kernel
private theorem step210 : Fast.pass 1 2 5 = true := by decide +kernel
private theorem step211 : Fast.pass 6 2 1 = true := by decide +kernel
private theorem step212 : Fast.pass 7 1 2 = true := by decide +kernel
private theorem step213 : Fast.pass 1 2 8 = true := by decide +kernel
private theorem step214 : Fast.pass 1 2 9 = true := by decide +kernel
private theorem step215 : Fast.pass 1 2 10 = true := by decide +kernel
private theorem step216 : Fast.pass 11 2 1 = true := by decide +kernel
private theorem step217 : Fast.pass 1 2 12 = true := by decide +kernel
private theorem step218 : Fast.pass 1 2 13 = true := by decide +kernel
private theorem step219 : Fast.pass 1 2 14 = true := by decide +kernel
private theorem step220 : Fast.pass 1 2 15 = true := by decide +kernel
private theorem step221 : Fast.pass 1 2 16 = true := by decide +kernel
private theorem step222 : Fast.pass 17 1 2 = true := by decide +kernel
private theorem step223 : Fast.pass 1 2 18 = true := by decide +kernel

theorem run07 : Run 196 28 :=
  fun k => by
    fin_cases k
    · exact step196
    · exact step197
    · exact step198
    · exact step199
    · exact step200
    · exact step201
    · exact step202
    · exact step203
    · exact step204
    · exact step205
    · exact step206
    · exact step207
    · exact step208
    · exact step209
    · exact step210
    · exact step211
    · exact step212
    · exact step213
    · exact step214
    · exact step215
    · exact step216
    · exact step217
    · exact step218
    · exact step219
    · exact step220
    · exact step221
    · exact step222
    · exact step223

end T22.Labelled.Fold
