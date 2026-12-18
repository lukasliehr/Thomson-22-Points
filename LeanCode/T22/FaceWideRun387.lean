import T22.FaceWideData387

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs387 : book387.rates.valid wideWitness387.q job387.mesh job387.rule := by decide +kernel
private theorem e387_0 : Tight.layer book387 job387 allowance387 0 = true := by decide +kernel
private theorem e387_1 : Tight.layer book387 job387 allowance387 1 = true := by decide +kernel
private theorem e387_2 : Tight.layer book387 job387 allowance387 2 = true := by decide +kernel
private theorem e387_3 : Tight.layer book387 job387 allowance387 3 = true := by decide +kernel
private theorem e387_4 : Tight.layer book387 job387 allowance387 4 = true := by decide +kernel
private theorem e387_5 : Tight.layer book387 job387 allowance387 5 = true := by decide +kernel
private theorem e387_6 : Tight.layer book387 job387 allowance387 6 = true := by decide +kernel
private theorem e387_7 : Tight.layer book387 job387 allowance387 7 = true := by decide +kernel
private theorem e387_8 : Tight.layer book387 job387 allowance387 8 = true := by decide +kernel
private theorem e387_9 : Tight.layer book387 job387 allowance387 9 = true := by decide +kernel
private theorem e387_10 : Tight.layer book387 job387 allowance387 10 = true := by decide +kernel
private theorem e387_11 : Tight.layer book387 job387 allowance387 11 = true := by decide +kernel
private theorem e387_12 : Tight.layer book387 job387 allowance387 12 = true := by decide +kernel
private theorem e387_13 : Tight.layer book387 job387 allowance387 13 = true := by decide +kernel
private theorem e387_14 : Tight.layer book387 job387 allowance387 14 = true := by decide +kernel
private theorem e387_15 : Tight.layer book387 job387 allowance387 15 = true := by decide +kernel
private theorem e387_16 : Tight.layer book387 job387 allowance387 16 = true := by decide +kernel
private theorem e387_17 : Tight.layer book387 job387 allowance387 17 = true := by decide +kernel
private theorem e387_18 : Tight.layer book387 job387 allowance387 18 = true := by decide +kernel
private theorem e387_19 : Tight.layer book387 job387 allowance387 19 = true := by decide +kernel
private theorem e387_20 : Tight.layer book387 job387 allowance387 20 = true := by decide +kernel

theorem scan387 : Tight.Scan book387 job387 allowance387 :=
  ⟨e387_0,e387_1,e387_2,e387_3,e387_4,e387_5,e387_6,e387_7,e387_8,e387_9,e387_10,e387_11,e387_12,e387_13,e387_14,e387_15,e387_16,e387_17,e387_18,e387_19,e387_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan387
