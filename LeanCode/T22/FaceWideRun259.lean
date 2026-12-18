import T22.FaceWideData259

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs259 : book259.rates.valid wideWitness259.q job259.mesh job259.rule := by decide +kernel
private theorem e259_0 : Tight.layer book259 job259 allowance259 0 = true := by decide +kernel
private theorem e259_1 : Tight.layer book259 job259 allowance259 1 = true := by decide +kernel
private theorem e259_2 : Tight.layer book259 job259 allowance259 2 = true := by decide +kernel
private theorem e259_3 : Tight.layer book259 job259 allowance259 3 = true := by decide +kernel
private theorem e259_4 : Tight.layer book259 job259 allowance259 4 = true := by decide +kernel
private theorem e259_5 : Tight.layer book259 job259 allowance259 5 = true := by decide +kernel
private theorem e259_6 : Tight.layer book259 job259 allowance259 6 = true := by decide +kernel
private theorem e259_7 : Tight.layer book259 job259 allowance259 7 = true := by decide +kernel
private theorem e259_8 : Tight.layer book259 job259 allowance259 8 = true := by decide +kernel
private theorem e259_9 : Tight.layer book259 job259 allowance259 9 = true := by decide +kernel
private theorem e259_10 : Tight.layer book259 job259 allowance259 10 = true := by decide +kernel
private theorem e259_11 : Tight.layer book259 job259 allowance259 11 = true := by decide +kernel
private theorem e259_12 : Tight.layer book259 job259 allowance259 12 = true := by decide +kernel
private theorem e259_13 : Tight.layer book259 job259 allowance259 13 = true := by decide +kernel
private theorem e259_14 : Tight.layer book259 job259 allowance259 14 = true := by decide +kernel
private theorem e259_15 : Tight.layer book259 job259 allowance259 15 = true := by decide +kernel
private theorem e259_16 : Tight.layer book259 job259 allowance259 16 = true := by decide +kernel
private theorem e259_17 : Tight.layer book259 job259 allowance259 17 = true := by decide +kernel
private theorem e259_18 : Tight.layer book259 job259 allowance259 18 = true := by decide +kernel
private theorem e259_19 : Tight.layer book259 job259 allowance259 19 = true := by decide +kernel
private theorem e259_20 : Tight.layer book259 job259 allowance259 20 = true := by decide +kernel

theorem scan259 : Tight.Scan book259 job259 allowance259 :=
  ⟨e259_0,e259_1,e259_2,e259_3,e259_4,e259_5,e259_6,e259_7,e259_8,e259_9,e259_10,e259_11,e259_12,e259_13,e259_14,e259_15,e259_16,e259_17,e259_18,e259_19,e259_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan259
