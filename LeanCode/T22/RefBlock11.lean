import T22.RefRun

namespace T22.Labelled.Fold
set_option maxHeartbeats 20000000
set_option maxRecDepth 52000
set_option Elab.async false

private theorem step308 : Fast.pass 10 14 1 = true := by decide +kernel
private theorem step309 : Fast.pass 1 10 16 = true := by decide +kernel
private theorem step310 : Fast.pass 17 1 10 = true := by decide +kernel
private theorem step311 : Fast.pass 19 1 10 = true := by decide +kernel
private theorem step312 : Fast.pass 1 10 20 = true := by decide +kernel
private theorem step313 : Fast.pass 21 10 1 = true := by decide +kernel
private theorem step314 : Fast.pass 11 13 1 = true := by decide +kernel
private theorem step315 : Fast.pass 11 14 1 = true := by decide +kernel
private theorem step316 : Fast.pass 11 16 1 = true := by decide +kernel
private theorem step317 : Fast.pass 17 1 11 = true := by decide +kernel
private theorem step318 : Fast.pass 11 19 1 = true := by decide +kernel
private theorem step319 : Fast.pass 11 20 1 = true := by decide +kernel
private theorem step320 : Fast.pass 11 21 1 = true := by decide +kernel
private theorem step321 : Fast.pass 1 12 13 = true := by decide +kernel
private theorem step322 : Fast.pass 12 14 1 = true := by decide +kernel
private theorem step323 : Fast.pass 17 1 12 = true := by decide +kernel
private theorem step324 : Fast.pass 1 12 21 = true := by decide +kernel
private theorem step325 : Fast.pass 1 13 14 = true := by decide +kernel
private theorem step326 : Fast.pass 15 13 1 = true := by decide +kernel
private theorem step327 : Fast.pass 16 13 1 = true := by decide +kernel
private theorem step328 : Fast.pass 17 1 13 = true := by decide +kernel
private theorem step329 : Fast.pass 1 18 13 = true := by decide +kernel
private theorem step330 : Fast.pass 19 1 13 = true := by decide +kernel
private theorem step331 : Fast.pass 1 13 20 = true := by decide +kernel
private theorem step332 : Fast.pass 1 13 21 = true := by decide +kernel
private theorem step333 : Fast.pass 14 16 1 = true := by decide +kernel
private theorem step334 : Fast.pass 17 1 14 = true := by decide +kernel
private theorem step335 : Fast.pass 1 18 14 = true := by decide +kernel

theorem run11 : Run 308 28 :=
  fun k => by
    fin_cases k
    · exact step308
    · exact step309
    · exact step310
    · exact step311
    · exact step312
    · exact step313
    · exact step314
    · exact step315
    · exact step316
    · exact step317
    · exact step318
    · exact step319
    · exact step320
    · exact step321
    · exact step322
    · exact step323
    · exact step324
    · exact step325
    · exact step326
    · exact step327
    · exact step328
    · exact step329
    · exact step330
    · exact step331
    · exact step332
    · exact step333
    · exact step334
    · exact step335

end T22.Labelled.Fold
