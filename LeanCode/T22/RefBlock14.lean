import T22.RefRun

namespace T22.Labelled.Fold
set_option maxHeartbeats 20000000
set_option maxRecDepth 52000
set_option Elab.async false

private theorem step392 : Fast.pass 2 8 20 = true := by decide +kernel
private theorem step393 : Fast.pass 2 9 10 = true := by decide +kernel
private theorem step394 : Fast.pass 11 9 2 = true := by decide +kernel
private theorem step395 : Fast.pass 2 9 12 = true := by decide +kernel
private theorem step396 : Fast.pass 2 9 13 = true := by decide +kernel
private theorem step397 : Fast.pass 2 9 14 = true := by decide +kernel
private theorem step398 : Fast.pass 2 9 15 = true := by decide +kernel
private theorem step399 : Fast.pass 2 9 16 = true := by decide +kernel
private theorem step400 : Fast.pass 17 9 2 = true := by decide +kernel
private theorem step401 : Fast.pass 2 9 18 = true := by decide +kernel
private theorem step402 : Fast.pass 2 9 19 = true := by decide +kernel
private theorem step403 : Fast.pass 2 9 20 = true := by decide +kernel
private theorem step404 : Fast.pass 21 2 9 = true := by decide +kernel
private theorem step405 : Fast.pass 11 10 2 = true := by decide +kernel
private theorem step406 : Fast.pass 10 14 2 = true := by decide +kernel
private theorem step407 : Fast.pass 10 18 2 = true := by decide +kernel
private theorem step408 : Fast.pass 2 20 10 = true := by decide +kernel
private theorem step409 : Fast.pass 21 2 10 = true := by decide +kernel
private theorem step410 : Fast.pass 11 2 12 = true := by decide +kernel
private theorem step411 : Fast.pass 11 2 13 = true := by decide +kernel
private theorem step412 : Fast.pass 11 14 2 = true := by decide +kernel
private theorem step413 : Fast.pass 11 2 15 = true := by decide +kernel
private theorem step414 : Fast.pass 11 16 2 = true := by decide +kernel
private theorem step415 : Fast.pass 11 2 17 = true := by decide +kernel
private theorem step416 : Fast.pass 11 18 2 = true := by decide +kernel
private theorem step417 : Fast.pass 11 19 2 = true := by decide +kernel
private theorem step418 : Fast.pass 11 2 20 = true := by decide +kernel
private theorem step419 : Fast.pass 11 21 2 = true := by decide +kernel

theorem run14 : Run 392 28 :=
  fun k => by
    fin_cases k
    · exact step392
    · exact step393
    · exact step394
    · exact step395
    · exact step396
    · exact step397
    · exact step398
    · exact step399
    · exact step400
    · exact step401
    · exact step402
    · exact step403
    · exact step404
    · exact step405
    · exact step406
    · exact step407
    · exact step408
    · exact step409
    · exact step410
    · exact step411
    · exact step412
    · exact step413
    · exact step414
    · exact step415
    · exact step416
    · exact step417
    · exact step418
    · exact step419

end T22.Labelled.Fold
