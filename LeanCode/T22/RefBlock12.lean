import T22.RefRun

namespace T22.Labelled.Fold
set_option maxHeartbeats 20000000
set_option maxRecDepth 52000
set_option Elab.async false

private theorem step336 : Fast.pass 1 14 21 = true := by decide +kernel
private theorem step337 : Fast.pass 17 15 1 = true := by decide +kernel
private theorem step338 : Fast.pass 21 15 1 = true := by decide +kernel
private theorem step339 : Fast.pass 17 1 16 = true := by decide +kernel
private theorem step340 : Fast.pass 1 18 16 = true := by decide +kernel
private theorem step341 : Fast.pass 16 1 20 = true := by decide +kernel
private theorem step342 : Fast.pass 17 18 1 = true := by decide +kernel
private theorem step343 : Fast.pass 17 1 19 = true := by decide +kernel
private theorem step344 : Fast.pass 17 1 20 = true := by decide +kernel
private theorem step345 : Fast.pass 17 21 1 = true := by decide +kernel
private theorem step346 : Fast.pass 19 1 18 = true := by decide +kernel
private theorem step347 : Fast.pass 1 18 20 = true := by decide +kernel
private theorem step348 : Fast.pass 1 18 21 = true := by decide +kernel
private theorem step349 : Fast.pass 19 1 20 = true := by decide +kernel
private theorem step350 : Fast.pass 21 20 1 = true := by decide +kernel
private theorem step351 : Fast.pass 3 2 5 = true := by decide +kernel
private theorem step352 : Fast.pass 3 2 7 = true := by decide +kernel
private theorem step353 : Fast.pass 3 2 9 = true := by decide +kernel
private theorem step354 : Fast.pass 3 2 11 = true := by decide +kernel
private theorem step355 : Fast.pass 3 2 18 = true := by decide +kernel
private theorem step356 : Fast.pass 3 2 20 = true := by decide +kernel
private theorem step357 : Fast.pass 11 2 4 = true := by decide +kernel
private theorem step358 : Fast.pass 2 4 18 = true := by decide +kernel
private theorem step359 : Fast.pass 2 4 20 = true := by decide +kernel
private theorem step360 : Fast.pass 6 2 5 = true := by decide +kernel
private theorem step361 : Fast.pass 7 5 2 = true := by decide +kernel
private theorem step362 : Fast.pass 2 8 5 = true := by decide +kernel
private theorem step363 : Fast.pass 2 9 5 = true := by decide +kernel

theorem run12 : Run 336 28 :=
  fun k => by
    fin_cases k
    · exact step336
    · exact step337
    · exact step338
    · exact step339
    · exact step340
    · exact step341
    · exact step342
    · exact step343
    · exact step344
    · exact step345
    · exact step346
    · exact step347
    · exact step348
    · exact step349
    · exact step350
    · exact step351
    · exact step352
    · exact step353
    · exact step354
    · exact step355
    · exact step356
    · exact step357
    · exact step358
    · exact step359
    · exact step360
    · exact step361
    · exact step362
    · exact step363

end T22.Labelled.Fold
