import T22.FaceWideData5190

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs5190 : book5190.rates.valid wideWitness5190.q job5190.mesh job5190.rule := by decide +kernel
private theorem e5190_0 : Tight.layer book5190 job5190 allowance5190 0 = true := by decide +kernel
private theorem e5190_1 : Tight.layer book5190 job5190 allowance5190 1 = true := by decide +kernel
private theorem e5190_2 : Tight.layer book5190 job5190 allowance5190 2 = true := by decide +kernel
private theorem e5190_3 : Tight.layer book5190 job5190 allowance5190 3 = true := by decide +kernel
private theorem e5190_4 : Tight.layer book5190 job5190 allowance5190 4 = true := by decide +kernel
private theorem e5190_5 : Tight.layer book5190 job5190 allowance5190 5 = true := by decide +kernel
private theorem e5190_6 : Tight.layer book5190 job5190 allowance5190 6 = true := by decide +kernel
private theorem e5190_7 : Tight.layer book5190 job5190 allowance5190 7 = true := by decide +kernel
private theorem e5190_8 : Tight.layer book5190 job5190 allowance5190 8 = true := by decide +kernel
private theorem e5190_9 : Tight.layer book5190 job5190 allowance5190 9 = true := by decide +kernel
private theorem e5190_10 : Tight.layer book5190 job5190 allowance5190 10 = true := by decide +kernel
private theorem e5190_11 : Tight.layer book5190 job5190 allowance5190 11 = true := by decide +kernel
private theorem e5190_12 : Tight.layer book5190 job5190 allowance5190 12 = true := by decide +kernel
private theorem e5190_13 : Tight.layer book5190 job5190 allowance5190 13 = true := by decide +kernel
private theorem e5190_14 : Tight.layer book5190 job5190 allowance5190 14 = true := by decide +kernel
private theorem e5190_15 : Tight.layer book5190 job5190 allowance5190 15 = true := by decide +kernel
private theorem e5190_16 : Tight.layer book5190 job5190 allowance5190 16 = true := by decide +kernel
private theorem e5190_17 : Tight.layer book5190 job5190 allowance5190 17 = true := by decide +kernel
private theorem e5190_18 : Tight.layer book5190 job5190 allowance5190 18 = true := by decide +kernel
private theorem e5190_19 : Tight.layer book5190 job5190 allowance5190 19 = true := by decide +kernel
private theorem e5190_20 : Tight.layer book5190 job5190 allowance5190 20 = true := by decide +kernel

theorem scan5190 : Tight.Scan book5190 job5190 allowance5190 :=
  ⟨e5190_0,e5190_1,e5190_2,e5190_3,e5190_4,e5190_5,e5190_6,e5190_7,e5190_8,e5190_9,e5190_10,e5190_11,e5190_12,e5190_13,e5190_14,e5190_15,e5190_16,e5190_17,e5190_18,e5190_19,e5190_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan5190
