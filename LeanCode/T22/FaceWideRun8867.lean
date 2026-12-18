import T22.FaceWideData8867

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs8867 : book8867.rates.valid wideWitness8867.q job8867.mesh job8867.rule := by decide +kernel
private theorem e8867_0 : Tight.layer book8867 job8867 allowance8867 0 = true := by decide +kernel
private theorem e8867_1 : Tight.layer book8867 job8867 allowance8867 1 = true := by decide +kernel
private theorem e8867_2 : Tight.layer book8867 job8867 allowance8867 2 = true := by decide +kernel
private theorem e8867_3 : Tight.layer book8867 job8867 allowance8867 3 = true := by decide +kernel
private theorem e8867_4 : Tight.layer book8867 job8867 allowance8867 4 = true := by decide +kernel
private theorem e8867_5 : Tight.layer book8867 job8867 allowance8867 5 = true := by decide +kernel
private theorem e8867_6 : Tight.layer book8867 job8867 allowance8867 6 = true := by decide +kernel
private theorem e8867_7 : Tight.layer book8867 job8867 allowance8867 7 = true := by decide +kernel
private theorem e8867_8 : Tight.layer book8867 job8867 allowance8867 8 = true := by decide +kernel
private theorem e8867_9 : Tight.layer book8867 job8867 allowance8867 9 = true := by decide +kernel
private theorem e8867_10 : Tight.layer book8867 job8867 allowance8867 10 = true := by decide +kernel
private theorem e8867_11 : Tight.layer book8867 job8867 allowance8867 11 = true := by decide +kernel
private theorem e8867_12 : Tight.layer book8867 job8867 allowance8867 12 = true := by decide +kernel
private theorem e8867_13 : Tight.layer book8867 job8867 allowance8867 13 = true := by decide +kernel
private theorem e8867_14 : Tight.layer book8867 job8867 allowance8867 14 = true := by decide +kernel
private theorem e8867_15 : Tight.layer book8867 job8867 allowance8867 15 = true := by decide +kernel
private theorem e8867_16 : Tight.layer book8867 job8867 allowance8867 16 = true := by decide +kernel
private theorem e8867_17 : Tight.layer book8867 job8867 allowance8867 17 = true := by decide +kernel
private theorem e8867_18 : Tight.layer book8867 job8867 allowance8867 18 = true := by decide +kernel
private theorem e8867_19 : Tight.layer book8867 job8867 allowance8867 19 = true := by decide +kernel
private theorem e8867_20 : Tight.layer book8867 job8867 allowance8867 20 = true := by decide +kernel

theorem scan8867 : Tight.Scan book8867 job8867 allowance8867 :=
  ⟨e8867_0,e8867_1,e8867_2,e8867_3,e8867_4,e8867_5,e8867_6,e8867_7,e8867_8,e8867_9,e8867_10,e8867_11,e8867_12,e8867_13,e8867_14,e8867_15,e8867_16,e8867_17,e8867_18,e8867_19,e8867_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan8867
