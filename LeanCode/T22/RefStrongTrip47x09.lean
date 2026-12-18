import T22.RefStrongLinks47

namespace T22.Labelled.Seal
set_option maxRecDepth 50000
set_option maxHeartbeats 25000000
set_option Elab.async false
private theorem cell504 : ordinary47.pass 21 20 7 = true := by decide +kernel
private theorem cell505 : ordinary47.pass 11 20 8 = true := by decide +kernel
private theorem cell506 : ordinary47.pass 14 15 8 = true := by decide +kernel
private theorem cell507 : ordinary47.pass 14 8 21 = true := by decide +kernel
private theorem cell508 : ordinary47.pass 15 20 8 = true := by decide +kernel
private theorem cell509 : ordinary47.pass 16 8 20 = true := by decide +kernel
private theorem cell510 : ordinary47.pass 21 20 8 = true := by decide +kernel
private theorem cell511 : ordinary47.pass 10 12 15 = true := by decide +kernel
private theorem cell512 : ordinary47.pass 21 10 14 = true := by decide +kernel
private theorem cell513 : ordinary47.pass 10 20 15 = true := by decide +kernel
private theorem cell514 : ordinary47.pass 14 13 15 = true := by decide +kernel
private theorem cell515 : ordinary47.pass 14 13 21 = true := by decide +kernel
private theorem cell516 : ordinary47.pass 13 20 15 = true := by decide +kernel
private theorem cell517 : ordinary47.pass 21 20 13 = true := by decide +kernel
private theorem cell518 : ordinary47.pass 14 15 20 = true := by decide +kernel
private theorem cell519 : ordinary47.pass 14 15 21 = true := by decide +kernel

theorem strong47_9 : route47.Run ordinary47 504 16 :=
  fun k => by
    fin_cases k
    · exact cell504
    · exact cell505
    · exact cell506
    · exact cell507
    · exact cell508
    · exact cell509
    · exact cell510
    · exact cell511
    · exact cell512
    · exact cell513
    · exact cell514
    · exact cell515
    · exact cell516
    · exact cell517
    · exact cell518
    · exact cell519

end T22.Labelled.Seal
