import T22.RefRun

namespace T22.Labelled.Fold
set_option maxHeartbeats 20000000
set_option maxRecDepth 52000
set_option Elab.async false

private theorem step420 : Fast.pass 2 20 12 = true := by decide +kernel
private theorem step421 : Fast.pass 18 13 2 = true := by decide +kernel
private theorem step422 : Fast.pass 2 13 20 = true := by decide +kernel
private theorem step423 : Fast.pass 21 2 14 = true := by decide +kernel
private theorem step424 : Fast.pass 2 18 15 = true := by decide +kernel
private theorem step425 : Fast.pass 17 18 2 = true := by decide +kernel
private theorem step426 : Fast.pass 17 20 2 = true := by decide +kernel
private theorem step427 : Fast.pass 18 19 2 = true := by decide +kernel
private theorem step428 : Fast.pass 2 20 18 = true := by decide +kernel
private theorem step429 : Fast.pass 21 2 18 = true := by decide +kernel
private theorem step430 : Fast.pass 19 2 20 = true := by decide +kernel
private theorem step431 : Fast.pass 21 2 20 = true := by decide +kernel
private theorem step432 : Fast.pass 3 4 5 = true := by decide +kernel
private theorem step433 : Fast.pass 3 4 7 = true := by decide +kernel
private theorem step434 : Fast.pass 3 4 9 = true := by decide +kernel
private theorem step435 : Fast.pass 3 4 11 = true := by decide +kernel
private theorem step436 : Fast.pass 3 4 18 = true := by decide +kernel
private theorem step437 : Fast.pass 3 4 20 = true := by decide +kernel
private theorem step438 : Fast.pass 3 6 5 = true := by decide +kernel
private theorem step439 : Fast.pass 7 5 3 = true := by decide +kernel
private theorem step440 : Fast.pass 3 8 5 = true := by decide +kernel
private theorem step441 : Fast.pass 3 5 9 = true := by decide +kernel
private theorem step442 : Fast.pass 3 5 10 = true := by decide +kernel
private theorem step443 : Fast.pass 11 5 3 = true := by decide +kernel
private theorem step444 : Fast.pass 3 12 5 = true := by decide +kernel
private theorem step445 : Fast.pass 3 14 5 = true := by decide +kernel
private theorem step446 : Fast.pass 3 15 5 = true := by decide +kernel
private theorem step447 : Fast.pass 3 16 5 = true := by decide +kernel

theorem run15 : Run 420 28 :=
  fun k => by
    fin_cases k
    · exact step420
    · exact step421
    · exact step422
    · exact step423
    · exact step424
    · exact step425
    · exact step426
    · exact step427
    · exact step428
    · exact step429
    · exact step430
    · exact step431
    · exact step432
    · exact step433
    · exact step434
    · exact step435
    · exact step436
    · exact step437
    · exact step438
    · exact step439
    · exact step440
    · exact step441
    · exact step442
    · exact step443
    · exact step444
    · exact step445
    · exact step446
    · exact step447

end T22.Labelled.Fold
