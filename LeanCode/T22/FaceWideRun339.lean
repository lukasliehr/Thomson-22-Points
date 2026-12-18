import T22.FaceWideData339

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs339 : book339.rates.valid wideWitness339.q job339.mesh job339.rule := by decide +kernel
private theorem e339_0 : Tight.layer book339 job339 allowance339 0 = true := by decide +kernel
private theorem e339_1 : Tight.layer book339 job339 allowance339 1 = true := by decide +kernel
private theorem e339_2 : Tight.layer book339 job339 allowance339 2 = true := by decide +kernel
private theorem e339_3 : Tight.layer book339 job339 allowance339 3 = true := by decide +kernel
private theorem e339_4 : Tight.layer book339 job339 allowance339 4 = true := by decide +kernel
private theorem e339_5 : Tight.layer book339 job339 allowance339 5 = true := by decide +kernel
private theorem e339_6 : Tight.layer book339 job339 allowance339 6 = true := by decide +kernel
private theorem e339_7 : Tight.layer book339 job339 allowance339 7 = true := by decide +kernel
private theorem e339_8 : Tight.layer book339 job339 allowance339 8 = true := by decide +kernel
private theorem e339_9 : Tight.layer book339 job339 allowance339 9 = true := by decide +kernel
private theorem e339_10 : Tight.layer book339 job339 allowance339 10 = true := by decide +kernel
private theorem e339_11 : Tight.layer book339 job339 allowance339 11 = true := by decide +kernel
private theorem e339_12 : Tight.layer book339 job339 allowance339 12 = true := by decide +kernel
private theorem e339_13 : Tight.layer book339 job339 allowance339 13 = true := by decide +kernel
private theorem e339_14 : Tight.layer book339 job339 allowance339 14 = true := by decide +kernel
private theorem e339_15 : Tight.layer book339 job339 allowance339 15 = true := by decide +kernel
private theorem e339_16 : Tight.layer book339 job339 allowance339 16 = true := by decide +kernel
private theorem e339_17 : Tight.layer book339 job339 allowance339 17 = true := by decide +kernel
private theorem e339_18 : Tight.layer book339 job339 allowance339 18 = true := by decide +kernel
private theorem e339_19 : Tight.layer book339 job339 allowance339 19 = true := by decide +kernel
private theorem e339_20 : Tight.layer book339 job339 allowance339 20 = true := by decide +kernel

theorem scan339 : Tight.Scan book339 job339 allowance339 :=
  ⟨e339_0,e339_1,e339_2,e339_3,e339_4,e339_5,e339_6,e339_7,e339_8,e339_9,e339_10,e339_11,e339_12,e339_13,e339_14,e339_15,e339_16,e339_17,e339_18,e339_19,e339_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan339
