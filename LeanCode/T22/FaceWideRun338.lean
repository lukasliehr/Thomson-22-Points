import T22.FaceWideData338

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs338 : book338.rates.valid wideWitness338.q job338.mesh job338.rule := by decide +kernel
private theorem e338_0 : Tight.layer book338 job338 allowance338 0 = true := by decide +kernel
private theorem e338_1 : Tight.layer book338 job338 allowance338 1 = true := by decide +kernel
private theorem e338_2 : Tight.layer book338 job338 allowance338 2 = true := by decide +kernel
private theorem e338_3 : Tight.layer book338 job338 allowance338 3 = true := by decide +kernel
private theorem e338_4 : Tight.layer book338 job338 allowance338 4 = true := by decide +kernel
private theorem e338_5 : Tight.layer book338 job338 allowance338 5 = true := by decide +kernel
private theorem e338_6 : Tight.layer book338 job338 allowance338 6 = true := by decide +kernel
private theorem e338_7 : Tight.layer book338 job338 allowance338 7 = true := by decide +kernel
private theorem e338_8 : Tight.layer book338 job338 allowance338 8 = true := by decide +kernel
private theorem e338_9 : Tight.layer book338 job338 allowance338 9 = true := by decide +kernel
private theorem e338_10 : Tight.layer book338 job338 allowance338 10 = true := by decide +kernel
private theorem e338_11 : Tight.layer book338 job338 allowance338 11 = true := by decide +kernel
private theorem e338_12 : Tight.layer book338 job338 allowance338 12 = true := by decide +kernel
private theorem e338_13 : Tight.layer book338 job338 allowance338 13 = true := by decide +kernel
private theorem e338_14 : Tight.layer book338 job338 allowance338 14 = true := by decide +kernel
private theorem e338_15 : Tight.layer book338 job338 allowance338 15 = true := by decide +kernel
private theorem e338_16 : Tight.layer book338 job338 allowance338 16 = true := by decide +kernel
private theorem e338_17 : Tight.layer book338 job338 allowance338 17 = true := by decide +kernel
private theorem e338_18 : Tight.layer book338 job338 allowance338 18 = true := by decide +kernel
private theorem e338_19 : Tight.layer book338 job338 allowance338 19 = true := by decide +kernel
private theorem e338_20 : Tight.layer book338 job338 allowance338 20 = true := by decide +kernel

theorem scan338 : Tight.Scan book338 job338 allowance338 :=
  ⟨e338_0,e338_1,e338_2,e338_3,e338_4,e338_5,e338_6,e338_7,e338_8,e338_9,e338_10,e338_11,e338_12,e338_13,e338_14,e338_15,e338_16,e338_17,e338_18,e338_19,e338_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan338
