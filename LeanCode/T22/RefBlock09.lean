import T22.RefRun

namespace T22.Labelled.Fold
set_option maxHeartbeats 20000000
set_option maxRecDepth 52000
set_option Elab.async false

private theorem step252 : Fast.pass 1 5 13 = true := by decide +kernel
private theorem step253 : Fast.pass 1 5 14 = true := by decide +kernel
private theorem step254 : Fast.pass 1 5 15 = true := by decide +kernel
private theorem step255 : Fast.pass 1 5 16 = true := by decide +kernel
private theorem step256 : Fast.pass 17 1 5 = true := by decide +kernel
private theorem step257 : Fast.pass 1 18 5 = true := by decide +kernel
private theorem step258 : Fast.pass 1 5 20 = true := by decide +kernel
private theorem step259 : Fast.pass 1 5 21 = true := by decide +kernel
private theorem step260 : Fast.pass 7 1 6 = true := by decide +kernel
private theorem step261 : Fast.pass 6 8 1 = true := by decide +kernel
private theorem step262 : Fast.pass 6 9 1 = true := by decide +kernel
private theorem step263 : Fast.pass 6 10 1 = true := by decide +kernel
private theorem step264 : Fast.pass 6 1 12 = true := by decide +kernel
private theorem step265 : Fast.pass 6 13 1 = true := by decide +kernel
private theorem step266 : Fast.pass 6 14 1 = true := by decide +kernel
private theorem step267 : Fast.pass 6 16 1 = true := by decide +kernel
private theorem step268 : Fast.pass 17 1 6 = true := by decide +kernel
private theorem step269 : Fast.pass 6 18 1 = true := by decide +kernel
private theorem step270 : Fast.pass 6 20 1 = true := by decide +kernel
private theorem step271 : Fast.pass 6 21 1 = true := by decide +kernel
private theorem step272 : Fast.pass 7 1 8 = true := by decide +kernel
private theorem step273 : Fast.pass 7 1 9 = true := by decide +kernel
private theorem step274 : Fast.pass 7 1 10 = true := by decide +kernel
private theorem step275 : Fast.pass 7 1 11 = true := by decide +kernel
private theorem step276 : Fast.pass 7 1 12 = true := by decide +kernel
private theorem step277 : Fast.pass 7 1 13 = true := by decide +kernel
private theorem step278 : Fast.pass 7 1 14 = true := by decide +kernel
private theorem step279 : Fast.pass 7 1 15 = true := by decide +kernel

theorem run09 : Run 252 28 :=
  fun k => by
    fin_cases k
    · exact step252
    · exact step253
    · exact step254
    · exact step255
    · exact step256
    · exact step257
    · exact step258
    · exact step259
    · exact step260
    · exact step261
    · exact step262
    · exact step263
    · exact step264
    · exact step265
    · exact step266
    · exact step267
    · exact step268
    · exact step269
    · exact step270
    · exact step271
    · exact step272
    · exact step273
    · exact step274
    · exact step275
    · exact step276
    · exact step277
    · exact step278
    · exact step279

end T22.Labelled.Fold
