import T22.FaceWideData342

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs342 : book342.rates.valid wideWitness342.q job342.mesh job342.rule := by decide +kernel
private theorem e342_0 : Tight.layer book342 job342 allowance342 0 = true := by decide +kernel
private theorem e342_1 : Tight.layer book342 job342 allowance342 1 = true := by decide +kernel
private theorem e342_2 : Tight.layer book342 job342 allowance342 2 = true := by decide +kernel
private theorem e342_3 : Tight.layer book342 job342 allowance342 3 = true := by decide +kernel
private theorem e342_4 : Tight.layer book342 job342 allowance342 4 = true := by decide +kernel
private theorem e342_5 : Tight.layer book342 job342 allowance342 5 = true := by decide +kernel
private theorem e342_6 : Tight.layer book342 job342 allowance342 6 = true := by decide +kernel
private theorem e342_7 : Tight.layer book342 job342 allowance342 7 = true := by decide +kernel
private theorem e342_8 : Tight.layer book342 job342 allowance342 8 = true := by decide +kernel
private theorem e342_9 : Tight.layer book342 job342 allowance342 9 = true := by decide +kernel
private theorem e342_10 : Tight.layer book342 job342 allowance342 10 = true := by decide +kernel
private theorem e342_11 : Tight.layer book342 job342 allowance342 11 = true := by decide +kernel
private theorem e342_12 : Tight.layer book342 job342 allowance342 12 = true := by decide +kernel
private theorem e342_13 : Tight.layer book342 job342 allowance342 13 = true := by decide +kernel
private theorem e342_14 : Tight.layer book342 job342 allowance342 14 = true := by decide +kernel
private theorem e342_15 : Tight.layer book342 job342 allowance342 15 = true := by decide +kernel
private theorem e342_16 : Tight.layer book342 job342 allowance342 16 = true := by decide +kernel
private theorem e342_17 : Tight.layer book342 job342 allowance342 17 = true := by decide +kernel
private theorem e342_18 : Tight.layer book342 job342 allowance342 18 = true := by decide +kernel
private theorem e342_19 : Tight.layer book342 job342 allowance342 19 = true := by decide +kernel
private theorem e342_20 : Tight.layer book342 job342 allowance342 20 = true := by decide +kernel

theorem scan342 : Tight.Scan book342 job342 allowance342 :=
  ⟨e342_0,e342_1,e342_2,e342_3,e342_4,e342_5,e342_6,e342_7,e342_8,e342_9,e342_10,e342_11,e342_12,e342_13,e342_14,e342_15,e342_16,e342_17,e342_18,e342_19,e342_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan342
