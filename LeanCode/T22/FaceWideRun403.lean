import T22.FaceWideData403

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs403 : book403.rates.valid wideWitness403.q job403.mesh job403.rule := by decide +kernel
private theorem e403_0 : Tight.layer book403 job403 allowance403 0 = true := by decide +kernel
private theorem e403_1 : Tight.layer book403 job403 allowance403 1 = true := by decide +kernel
private theorem e403_2 : Tight.layer book403 job403 allowance403 2 = true := by decide +kernel
private theorem e403_3 : Tight.layer book403 job403 allowance403 3 = true := by decide +kernel
private theorem e403_4 : Tight.layer book403 job403 allowance403 4 = true := by decide +kernel
private theorem e403_5 : Tight.layer book403 job403 allowance403 5 = true := by decide +kernel
private theorem e403_6 : Tight.layer book403 job403 allowance403 6 = true := by decide +kernel
private theorem e403_7 : Tight.layer book403 job403 allowance403 7 = true := by decide +kernel
private theorem e403_8 : Tight.layer book403 job403 allowance403 8 = true := by decide +kernel
private theorem e403_9 : Tight.layer book403 job403 allowance403 9 = true := by decide +kernel
private theorem e403_10 : Tight.layer book403 job403 allowance403 10 = true := by decide +kernel
private theorem e403_11 : Tight.layer book403 job403 allowance403 11 = true := by decide +kernel
private theorem e403_12 : Tight.layer book403 job403 allowance403 12 = true := by decide +kernel
private theorem e403_13 : Tight.layer book403 job403 allowance403 13 = true := by decide +kernel
private theorem e403_14 : Tight.layer book403 job403 allowance403 14 = true := by decide +kernel
private theorem e403_15 : Tight.layer book403 job403 allowance403 15 = true := by decide +kernel
private theorem e403_16 : Tight.layer book403 job403 allowance403 16 = true := by decide +kernel
private theorem e403_17 : Tight.layer book403 job403 allowance403 17 = true := by decide +kernel
private theorem e403_18 : Tight.layer book403 job403 allowance403 18 = true := by decide +kernel
private theorem e403_19 : Tight.layer book403 job403 allowance403 19 = true := by decide +kernel
private theorem e403_20 : Tight.layer book403 job403 allowance403 20 = true := by decide +kernel

theorem scan403 : Tight.Scan book403 job403 allowance403 :=
  ⟨e403_0,e403_1,e403_2,e403_3,e403_4,e403_5,e403_6,e403_7,e403_8,e403_9,e403_10,e403_11,e403_12,e403_13,e403_14,e403_15,e403_16,e403_17,e403_18,e403_19,e403_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan403
