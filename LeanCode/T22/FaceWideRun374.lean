import T22.FaceWideData374

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs374 : book374.rates.valid wideWitness374.q job374.mesh job374.rule := by decide +kernel
private theorem e374_0 : layer book374 job374 allowance374 0 = true := by decide +kernel
private theorem e374_1 : layer book374 job374 allowance374 1 = true := by decide +kernel
private theorem e374_2 : layer book374 job374 allowance374 2 = true := by decide +kernel
private theorem e374_3 : layer book374 job374 allowance374 3 = true := by decide +kernel
private theorem e374_4 : layer book374 job374 allowance374 4 = true := by decide +kernel
private theorem e374_5 : layer book374 job374 allowance374 5 = true := by decide +kernel
private theorem e374_6 : layer book374 job374 allowance374 6 = true := by decide +kernel
private theorem e374_7 : layer book374 job374 allowance374 7 = true := by decide +kernel
private theorem e374_8 : layer book374 job374 allowance374 8 = true := by decide +kernel
private theorem e374_9 : layer book374 job374 allowance374 9 = true := by decide +kernel
private theorem e374_10 : layer book374 job374 allowance374 10 = true := by decide +kernel
private theorem e374_11 : layer book374 job374 allowance374 11 = true := by decide +kernel
private theorem e374_12 : layer book374 job374 allowance374 12 = true := by decide +kernel
private theorem e374_13 : layer book374 job374 allowance374 13 = true := by decide +kernel
private theorem e374_14 : layer book374 job374 allowance374 14 = true := by decide +kernel
private theorem e374_15 : layer book374 job374 allowance374 15 = true := by decide +kernel
private theorem e374_16 : layer book374 job374 allowance374 16 = true := by decide +kernel
private theorem e374_17 : layer book374 job374 allowance374 17 = true := by decide +kernel
private theorem e374_18 : layer book374 job374 allowance374 18 = true := by decide +kernel
private theorem e374_19 : layer book374 job374 allowance374 19 = true := by decide +kernel
private theorem e374_20 : layer book374 job374 allowance374 20 = true := by decide +kernel

theorem scan374 : Scan book374 job374 allowance374 :=
  ⟨e374_0,e374_1,e374_2,e374_3,e374_4,e374_5,e374_6,e374_7,e374_8,e374_9,e374_10,e374_11,e374_12,e374_13,e374_14,e374_15,e374_16,e374_17,e374_18,e374_19,e374_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan374
