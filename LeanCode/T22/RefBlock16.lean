import T22.RefRun

namespace T22.Labelled.Fold
set_option maxHeartbeats 20000000
set_option maxRecDepth 52000
set_option Elab.async false

private theorem step448 : Fast.pass 3 17 5 = true := by decide +kernel
private theorem step449 : Fast.pass 3 19 5 = true := by decide +kernel
private theorem step450 : Fast.pass 3 20 5 = true := by decide +kernel
private theorem step451 : Fast.pass 3 6 7 = true := by decide +kernel
private theorem step452 : Fast.pass 6 9 3 = true := by decide +kernel
private theorem step453 : Fast.pass 3 20 6 = true := by decide +kernel
private theorem step454 : Fast.pass 3 8 7 = true := by decide +kernel
private theorem step455 : Fast.pass 7 10 3 = true := by decide +kernel
private theorem step456 : Fast.pass 3 11 7 = true := by decide +kernel
private theorem step457 : Fast.pass 3 12 7 = true := by decide +kernel
private theorem step458 : Fast.pass 3 7 13 = true := by decide +kernel
private theorem step459 : Fast.pass 3 14 7 = true := by decide +kernel
private theorem step460 : Fast.pass 3 15 7 = true := by decide +kernel
private theorem step461 : Fast.pass 3 16 7 = true := by decide +kernel
private theorem step462 : Fast.pass 7 17 3 = true := by decide +kernel
private theorem step463 : Fast.pass 7 18 3 = true := by decide +kernel
private theorem step464 : Fast.pass 3 19 7 = true := by decide +kernel
private theorem step465 : Fast.pass 3 20 7 = true := by decide +kernel
private theorem step466 : Fast.pass 7 21 3 = true := by decide +kernel
private theorem step467 : Fast.pass 3 8 11 = true := by decide +kernel
private theorem step468 : Fast.pass 3 8 18 = true := by decide +kernel
private theorem step469 : Fast.pass 3 13 9 = true := by decide +kernel
private theorem step470 : Fast.pass 3 14 9 = true := by decide +kernel
private theorem step471 : Fast.pass 3 15 9 = true := by decide +kernel
private theorem step472 : Fast.pass 3 16 9 = true := by decide +kernel
private theorem step473 : Fast.pass 17 9 3 = true := by decide +kernel
private theorem step474 : Fast.pass 3 18 9 = true := by decide +kernel
private theorem step475 : Fast.pass 3 19 9 = true := by decide +kernel

theorem run16 : Run 448 28 :=
  fun k => by
    fin_cases k
    · exact step448
    · exact step449
    · exact step450
    · exact step451
    · exact step452
    · exact step453
    · exact step454
    · exact step455
    · exact step456
    · exact step457
    · exact step458
    · exact step459
    · exact step460
    · exact step461
    · exact step462
    · exact step463
    · exact step464
    · exact step465
    · exact step466
    · exact step467
    · exact step468
    · exact step469
    · exact step470
    · exact step471
    · exact step472
    · exact step473
    · exact step474
    · exact step475

end T22.Labelled.Fold
