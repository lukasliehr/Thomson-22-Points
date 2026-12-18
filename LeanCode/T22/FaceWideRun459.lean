import T22.FaceWideData459

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs459 : book459.rates.valid wideWitness459.q job459.mesh job459.rule := by decide +kernel
private theorem e459_0 : Tight.layer book459 job459 allowance459 0 = true := by decide +kernel
private theorem e459_1 : Tight.layer book459 job459 allowance459 1 = true := by decide +kernel
private theorem e459_2 : Tight.layer book459 job459 allowance459 2 = true := by decide +kernel
private theorem e459_3 : Tight.layer book459 job459 allowance459 3 = true := by decide +kernel
private theorem e459_4 : Tight.layer book459 job459 allowance459 4 = true := by decide +kernel
private theorem e459_5 : Tight.layer book459 job459 allowance459 5 = true := by decide +kernel
private theorem e459_6 : Tight.layer book459 job459 allowance459 6 = true := by decide +kernel
private theorem e459_7 : Tight.layer book459 job459 allowance459 7 = true := by decide +kernel
private theorem e459_8 : Tight.layer book459 job459 allowance459 8 = true := by decide +kernel
private theorem e459_9 : Tight.layer book459 job459 allowance459 9 = true := by decide +kernel
private theorem e459_10 : Tight.layer book459 job459 allowance459 10 = true := by decide +kernel
private theorem e459_11 : Tight.layer book459 job459 allowance459 11 = true := by decide +kernel
private theorem e459_12 : Tight.layer book459 job459 allowance459 12 = true := by decide +kernel
private theorem e459_13 : Tight.layer book459 job459 allowance459 13 = true := by decide +kernel
private theorem e459_14 : Tight.layer book459 job459 allowance459 14 = true := by decide +kernel
private theorem e459_15 : Tight.layer book459 job459 allowance459 15 = true := by decide +kernel
private theorem e459_16 : Tight.layer book459 job459 allowance459 16 = true := by decide +kernel
private theorem e459_17 : Tight.layer book459 job459 allowance459 17 = true := by decide +kernel
private theorem e459_18 : Tight.layer book459 job459 allowance459 18 = true := by decide +kernel
private theorem e459_19 : Tight.layer book459 job459 allowance459 19 = true := by decide +kernel
private theorem e459_20 : Tight.layer book459 job459 allowance459 20 = true := by decide +kernel

theorem scan459 : Tight.Scan book459 job459 allowance459 :=
  ⟨e459_0,e459_1,e459_2,e459_3,e459_4,e459_5,e459_6,e459_7,e459_8,e459_9,e459_10,e459_11,e459_12,e459_13,e459_14,e459_15,e459_16,e459_17,e459_18,e459_19,e459_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan459
