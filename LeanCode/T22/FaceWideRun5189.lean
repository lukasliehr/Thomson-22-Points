import T22.FaceWideData5189

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs5189 : book5189.rates.valid wideWitness5189.q job5189.mesh job5189.rule := by decide +kernel
private theorem e5189_0 : Tight.layer book5189 job5189 allowance5189 0 = true := by decide +kernel
private theorem e5189_1 : Tight.layer book5189 job5189 allowance5189 1 = true := by decide +kernel
private theorem e5189_2 : Tight.layer book5189 job5189 allowance5189 2 = true := by decide +kernel
private theorem e5189_3 : Tight.layer book5189 job5189 allowance5189 3 = true := by decide +kernel
private theorem e5189_4 : Tight.layer book5189 job5189 allowance5189 4 = true := by decide +kernel
private theorem e5189_5 : Tight.layer book5189 job5189 allowance5189 5 = true := by decide +kernel
private theorem e5189_6 : Tight.layer book5189 job5189 allowance5189 6 = true := by decide +kernel
private theorem e5189_7 : Tight.layer book5189 job5189 allowance5189 7 = true := by decide +kernel
private theorem e5189_8 : Tight.layer book5189 job5189 allowance5189 8 = true := by decide +kernel
private theorem e5189_9 : Tight.layer book5189 job5189 allowance5189 9 = true := by decide +kernel
private theorem e5189_10 : Tight.layer book5189 job5189 allowance5189 10 = true := by decide +kernel
private theorem e5189_11 : Tight.layer book5189 job5189 allowance5189 11 = true := by decide +kernel
private theorem e5189_12 : Tight.layer book5189 job5189 allowance5189 12 = true := by decide +kernel
private theorem e5189_13 : Tight.layer book5189 job5189 allowance5189 13 = true := by decide +kernel
private theorem e5189_14 : Tight.layer book5189 job5189 allowance5189 14 = true := by decide +kernel
private theorem e5189_15 : Tight.layer book5189 job5189 allowance5189 15 = true := by decide +kernel
private theorem e5189_16 : Tight.layer book5189 job5189 allowance5189 16 = true := by decide +kernel
private theorem e5189_17 : Tight.layer book5189 job5189 allowance5189 17 = true := by decide +kernel
private theorem e5189_18 : Tight.layer book5189 job5189 allowance5189 18 = true := by decide +kernel
private theorem e5189_19 : Tight.layer book5189 job5189 allowance5189 19 = true := by decide +kernel
private theorem e5189_20 : Tight.layer book5189 job5189 allowance5189 20 = true := by decide +kernel

theorem scan5189 : Tight.Scan book5189 job5189 allowance5189 :=
  ⟨e5189_0,e5189_1,e5189_2,e5189_3,e5189_4,e5189_5,e5189_6,e5189_7,e5189_8,e5189_9,e5189_10,e5189_11,e5189_12,e5189_13,e5189_14,e5189_15,e5189_16,e5189_17,e5189_18,e5189_19,e5189_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan5189
