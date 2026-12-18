import T22.FaceWideData5191

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs5191 : book5191.rates.valid wideWitness5191.q job5191.mesh job5191.rule := by decide +kernel
private theorem e5191_0 : Tight.layer book5191 job5191 allowance5191 0 = true := by decide +kernel
private theorem e5191_1 : Tight.layer book5191 job5191 allowance5191 1 = true := by decide +kernel
private theorem e5191_2 : Tight.layer book5191 job5191 allowance5191 2 = true := by decide +kernel
private theorem e5191_3 : Tight.layer book5191 job5191 allowance5191 3 = true := by decide +kernel
private theorem e5191_4 : Tight.layer book5191 job5191 allowance5191 4 = true := by decide +kernel
private theorem e5191_5 : Tight.layer book5191 job5191 allowance5191 5 = true := by decide +kernel
private theorem e5191_6 : Tight.layer book5191 job5191 allowance5191 6 = true := by decide +kernel
private theorem e5191_7 : Tight.layer book5191 job5191 allowance5191 7 = true := by decide +kernel
private theorem e5191_8 : Tight.layer book5191 job5191 allowance5191 8 = true := by decide +kernel
private theorem e5191_9 : Tight.layer book5191 job5191 allowance5191 9 = true := by decide +kernel
private theorem e5191_10 : Tight.layer book5191 job5191 allowance5191 10 = true := by decide +kernel
private theorem e5191_11 : Tight.layer book5191 job5191 allowance5191 11 = true := by decide +kernel
private theorem e5191_12 : Tight.layer book5191 job5191 allowance5191 12 = true := by decide +kernel
private theorem e5191_13 : Tight.layer book5191 job5191 allowance5191 13 = true := by decide +kernel
private theorem e5191_14 : Tight.layer book5191 job5191 allowance5191 14 = true := by decide +kernel
private theorem e5191_15 : Tight.layer book5191 job5191 allowance5191 15 = true := by decide +kernel
private theorem e5191_16 : Tight.layer book5191 job5191 allowance5191 16 = true := by decide +kernel
private theorem e5191_17 : Tight.layer book5191 job5191 allowance5191 17 = true := by decide +kernel
private theorem e5191_18 : Tight.layer book5191 job5191 allowance5191 18 = true := by decide +kernel
private theorem e5191_19 : Tight.layer book5191 job5191 allowance5191 19 = true := by decide +kernel
private theorem e5191_20 : Tight.layer book5191 job5191 allowance5191 20 = true := by decide +kernel

theorem scan5191 : Tight.Scan book5191 job5191 allowance5191 :=
  ⟨e5191_0,e5191_1,e5191_2,e5191_3,e5191_4,e5191_5,e5191_6,e5191_7,e5191_8,e5191_9,e5191_10,e5191_11,e5191_12,e5191_13,e5191_14,e5191_15,e5191_16,e5191_17,e5191_18,e5191_19,e5191_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan5191
