import T22.RefRun

namespace T22.Labelled.Fold
set_option maxHeartbeats 20000000
set_option maxRecDepth 52000
set_option Elab.async false

private theorem step504 : Fast.pass 6 5 4 = true := by decide +kernel
private theorem step505 : Fast.pass 4 5 8 = true := by decide +kernel
private theorem step506 : Fast.pass 11 5 4 = true := by decide +kernel
private theorem step507 : Fast.pass 4 13 5 = true := by decide +kernel
private theorem step508 : Fast.pass 4 5 18 = true := by decide +kernel
private theorem step509 : Fast.pass 4 20 5 = true := by decide +kernel
private theorem step510 : Fast.pass 4 21 5 = true := by decide +kernel
private theorem step511 : Fast.pass 7 4 6 = true := by decide +kernel
private theorem step512 : Fast.pass 6 20 4 = true := by decide +kernel
private theorem step513 : Fast.pass 7 4 8 = true := by decide +kernel
private theorem step514 : Fast.pass 7 4 11 = true := by decide +kernel
private theorem step515 : Fast.pass 7 18 4 = true := by decide +kernel
private theorem step516 : Fast.pass 7 4 20 = true := by decide +kernel
private theorem step517 : Fast.pass 7 21 4 = true := by decide +kernel
private theorem step518 : Fast.pass 4 9 8 = true := by decide +kernel
private theorem step519 : Fast.pass 11 8 4 = true := by decide +kernel
private theorem step520 : Fast.pass 14 4 8 = true := by decide +kernel
private theorem step521 : Fast.pass 18 8 4 = true := by decide +kernel
private theorem step522 : Fast.pass 4 20 8 = true := by decide +kernel
private theorem step523 : Fast.pass 18 9 4 = true := by decide +kernel
private theorem step524 : Fast.pass 9 20 4 = true := by decide +kernel
private theorem step525 : Fast.pass 4 21 9 = true := by decide +kernel
private theorem step526 : Fast.pass 10 4 20 = true := by decide +kernel
private theorem step527 : Fast.pass 11 13 4 = true := by decide +kernel
private theorem step528 : Fast.pass 11 14 4 = true := by decide +kernel
private theorem step529 : Fast.pass 11 4 15 = true := by decide +kernel
private theorem step530 : Fast.pass 11 16 4 = true := by decide +kernel
private theorem step531 : Fast.pass 17 4 11 = true := by decide +kernel

theorem run18 : Run 504 28 :=
  fun k => by
    fin_cases k
    · exact step504
    · exact step505
    · exact step506
    · exact step507
    · exact step508
    · exact step509
    · exact step510
    · exact step511
    · exact step512
    · exact step513
    · exact step514
    · exact step515
    · exact step516
    · exact step517
    · exact step518
    · exact step519
    · exact step520
    · exact step521
    · exact step522
    · exact step523
    · exact step524
    · exact step525
    · exact step526
    · exact step527
    · exact step528
    · exact step529
    · exact step530
    · exact step531

end T22.Labelled.Fold
