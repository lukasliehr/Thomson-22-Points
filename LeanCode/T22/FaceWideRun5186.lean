import T22.FaceWideData5186

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs5186 : book5186.rates.valid wideWitness5186.q job5186.mesh job5186.rule := by decide +kernel
private theorem e5186_0 : Tight.layer book5186 job5186 allowance5186 0 = true := by decide +kernel
private theorem e5186_1 : Tight.layer book5186 job5186 allowance5186 1 = true := by decide +kernel
private theorem e5186_2 : Tight.layer book5186 job5186 allowance5186 2 = true := by decide +kernel
private theorem e5186_3 : Tight.layer book5186 job5186 allowance5186 3 = true := by decide +kernel
private theorem e5186_4 : Tight.layer book5186 job5186 allowance5186 4 = true := by decide +kernel
private theorem e5186_5 : Tight.layer book5186 job5186 allowance5186 5 = true := by decide +kernel
private theorem e5186_6 : Tight.layer book5186 job5186 allowance5186 6 = true := by decide +kernel
private theorem e5186_7 : Tight.layer book5186 job5186 allowance5186 7 = true := by decide +kernel
private theorem e5186_8 : Tight.layer book5186 job5186 allowance5186 8 = true := by decide +kernel
private theorem e5186_9 : Tight.layer book5186 job5186 allowance5186 9 = true := by decide +kernel
private theorem e5186_10 : Tight.layer book5186 job5186 allowance5186 10 = true := by decide +kernel
private theorem e5186_11 : Tight.layer book5186 job5186 allowance5186 11 = true := by decide +kernel
private theorem e5186_12 : Tight.layer book5186 job5186 allowance5186 12 = true := by decide +kernel
private theorem e5186_13 : Tight.layer book5186 job5186 allowance5186 13 = true := by decide +kernel
private theorem e5186_14 : Tight.layer book5186 job5186 allowance5186 14 = true := by decide +kernel
private theorem e5186_15 : Tight.layer book5186 job5186 allowance5186 15 = true := by decide +kernel
private theorem e5186_16 : Tight.layer book5186 job5186 allowance5186 16 = true := by decide +kernel
private theorem e5186_17 : Tight.layer book5186 job5186 allowance5186 17 = true := by decide +kernel
private theorem e5186_18 : Tight.layer book5186 job5186 allowance5186 18 = true := by decide +kernel
private theorem e5186_19 : Tight.layer book5186 job5186 allowance5186 19 = true := by decide +kernel
private theorem e5186_20 : Tight.layer book5186 job5186 allowance5186 20 = true := by decide +kernel

theorem scan5186 : Tight.Scan book5186 job5186 allowance5186 :=
  ⟨e5186_0,e5186_1,e5186_2,e5186_3,e5186_4,e5186_5,e5186_6,e5186_7,e5186_8,e5186_9,e5186_10,e5186_11,e5186_12,e5186_13,e5186_14,e5186_15,e5186_16,e5186_17,e5186_18,e5186_19,e5186_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan5186
