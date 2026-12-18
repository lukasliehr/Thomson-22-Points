import T22.RefRun

namespace T22.Labelled.Fold
set_option maxHeartbeats 20000000
set_option maxRecDepth 52000
set_option Elab.async false

private theorem step476 : Fast.pass 3 21 9 = true := by decide +kernel
private theorem step477 : Fast.pass 11 10 3 = true := by decide +kernel
private theorem step478 : Fast.pass 3 18 10 = true := by decide +kernel
private theorem step479 : Fast.pass 3 11 13 = true := by decide +kernel
private theorem step480 : Fast.pass 11 14 3 = true := by decide +kernel
private theorem step481 : Fast.pass 3 15 11 = true := by decide +kernel
private theorem step482 : Fast.pass 3 16 11 = true := by decide +kernel
private theorem step483 : Fast.pass 3 17 11 = true := by decide +kernel
private theorem step484 : Fast.pass 3 19 11 = true := by decide +kernel
private theorem step485 : Fast.pass 3 20 11 = true := by decide +kernel
private theorem step486 : Fast.pass 11 21 3 = true := by decide +kernel
private theorem step487 : Fast.pass 3 12 18 = true := by decide +kernel
private theorem step488 : Fast.pass 3 12 19 = true := by decide +kernel
private theorem step489 : Fast.pass 3 12 20 = true := by decide +kernel
private theorem step490 : Fast.pass 3 20 13 = true := by decide +kernel
private theorem step491 : Fast.pass 3 14 18 = true := by decide +kernel
private theorem step492 : Fast.pass 3 14 20 = true := by decide +kernel
private theorem step493 : Fast.pass 3 15 18 = true := by decide +kernel
private theorem step494 : Fast.pass 3 15 19 = true := by decide +kernel
private theorem step495 : Fast.pass 3 15 20 = true := by decide +kernel
private theorem step496 : Fast.pass 3 16 18 = true := by decide +kernel
private theorem step497 : Fast.pass 3 16 20 = true := by decide +kernel
private theorem step498 : Fast.pass 17 18 3 = true := by decide +kernel
private theorem step499 : Fast.pass 3 20 17 = true := by decide +kernel
private theorem step500 : Fast.pass 3 19 18 = true := by decide +kernel
private theorem step501 : Fast.pass 3 20 18 = true := by decide +kernel
private theorem step502 : Fast.pass 3 19 20 = true := by decide +kernel
private theorem step503 : Fast.pass 3 20 21 = true := by decide +kernel

theorem run17 : Run 476 28 :=
  fun k => by
    fin_cases k
    · exact step476
    · exact step477
    · exact step478
    · exact step479
    · exact step480
    · exact step481
    · exact step482
    · exact step483
    · exact step484
    · exact step485
    · exact step486
    · exact step487
    · exact step488
    · exact step489
    · exact step490
    · exact step491
    · exact step492
    · exact step493
    · exact step494
    · exact step495
    · exact step496
    · exact step497
    · exact step498
    · exact step499
    · exact step500
    · exact step501
    · exact step502
    · exact step503

end T22.Labelled.Fold
