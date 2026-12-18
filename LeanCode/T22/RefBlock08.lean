import T22.RefRun

namespace T22.Labelled.Fold
set_option maxHeartbeats 20000000
set_option maxRecDepth 52000
set_option Elab.async false

private theorem step224 : Fast.pass 1 2 20 = true := by decide +kernel
private theorem step225 : Fast.pass 1 2 21 = true := by decide +kernel
private theorem step226 : Fast.pass 3 1 5 = true := by decide +kernel
private theorem step227 : Fast.pass 7 1 3 = true := by decide +kernel
private theorem step228 : Fast.pass 3 1 9 = true := by decide +kernel
private theorem step229 : Fast.pass 3 1 11 = true := by decide +kernel
private theorem step230 : Fast.pass 3 14 1 = true := by decide +kernel
private theorem step231 : Fast.pass 3 16 1 = true := by decide +kernel
private theorem step232 : Fast.pass 3 1 18 = true := by decide +kernel
private theorem step233 : Fast.pass 3 1 20 = true := by decide +kernel
private theorem step234 : Fast.pass 1 4 5 = true := by decide +kernel
private theorem step235 : Fast.pass 6 1 4 = true := by decide +kernel
private theorem step236 : Fast.pass 7 1 4 = true := by decide +kernel
private theorem step237 : Fast.pass 1 4 8 = true := by decide +kernel
private theorem step238 : Fast.pass 9 1 4 = true := by decide +kernel
private theorem step239 : Fast.pass 11 4 1 = true := by decide +kernel
private theorem step240 : Fast.pass 1 4 12 = true := by decide +kernel
private theorem step241 : Fast.pass 1 4 14 = true := by decide +kernel
private theorem step242 : Fast.pass 1 18 4 = true := by decide +kernel
private theorem step243 : Fast.pass 4 1 20 = true := by decide +kernel
private theorem step244 : Fast.pass 4 21 1 = true := by decide +kernel
private theorem step245 : Fast.pass 6 5 1 = true := by decide +kernel
private theorem step246 : Fast.pass 7 1 5 = true := by decide +kernel
private theorem step247 : Fast.pass 1 5 8 = true := by decide +kernel
private theorem step248 : Fast.pass 9 1 5 = true := by decide +kernel
private theorem step249 : Fast.pass 1 5 10 = true := by decide +kernel
private theorem step250 : Fast.pass 11 5 1 = true := by decide +kernel
private theorem step251 : Fast.pass 1 12 5 = true := by decide +kernel

theorem run08 : Run 224 28 :=
  fun k => by
    fin_cases k
    · exact step224
    · exact step225
    · exact step226
    · exact step227
    · exact step228
    · exact step229
    · exact step230
    · exact step231
    · exact step232
    · exact step233
    · exact step234
    · exact step235
    · exact step236
    · exact step237
    · exact step238
    · exact step239
    · exact step240
    · exact step241
    · exact step242
    · exact step243
    · exact step244
    · exact step245
    · exact step246
    · exact step247
    · exact step248
    · exact step249
    · exact step250
    · exact step251

end T22.Labelled.Fold
