import T22.FaceWideData10409

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs10409 : book10409.rates.valid wideWitness10409.q job10409.mesh job10409.rule := by decide +kernel
private theorem e10409_0 : Tight.layer book10409 job10409 allowance10409 0 = true := by decide +kernel
private theorem e10409_1 : Tight.layer book10409 job10409 allowance10409 1 = true := by decide +kernel
private theorem e10409_2 : Tight.layer book10409 job10409 allowance10409 2 = true := by decide +kernel
private theorem e10409_3 : Tight.layer book10409 job10409 allowance10409 3 = true := by decide +kernel
private theorem e10409_4 : Tight.layer book10409 job10409 allowance10409 4 = true := by decide +kernel
private theorem e10409_5 : Tight.layer book10409 job10409 allowance10409 5 = true := by decide +kernel
private theorem e10409_6 : Tight.layer book10409 job10409 allowance10409 6 = true := by decide +kernel
private theorem e10409_7 : Tight.layer book10409 job10409 allowance10409 7 = true := by decide +kernel
private theorem e10409_8 : Tight.layer book10409 job10409 allowance10409 8 = true := by decide +kernel
private theorem e10409_9 : Tight.layer book10409 job10409 allowance10409 9 = true := by decide +kernel
private theorem e10409_10 : Tight.layer book10409 job10409 allowance10409 10 = true := by decide +kernel
private theorem e10409_11 : Tight.layer book10409 job10409 allowance10409 11 = true := by decide +kernel
private theorem e10409_12 : Tight.layer book10409 job10409 allowance10409 12 = true := by decide +kernel
private theorem e10409_13 : Tight.layer book10409 job10409 allowance10409 13 = true := by decide +kernel
private theorem e10409_14 : Tight.layer book10409 job10409 allowance10409 14 = true := by decide +kernel
private theorem e10409_15 : Tight.layer book10409 job10409 allowance10409 15 = true := by decide +kernel
private theorem e10409_16 : Tight.layer book10409 job10409 allowance10409 16 = true := by decide +kernel
private theorem e10409_17 : Tight.layer book10409 job10409 allowance10409 17 = true := by decide +kernel
private theorem e10409_18 : Tight.layer book10409 job10409 allowance10409 18 = true := by decide +kernel
private theorem e10409_19 : Tight.layer book10409 job10409 allowance10409 19 = true := by decide +kernel
private theorem e10409_20 : Tight.layer book10409 job10409 allowance10409 20 = true := by decide +kernel

theorem scan10409 : Tight.Scan book10409 job10409 allowance10409 :=
  ⟨e10409_0,e10409_1,e10409_2,e10409_3,e10409_4,e10409_5,e10409_6,e10409_7,e10409_8,e10409_9,e10409_10,e10409_11,e10409_12,e10409_13,e10409_14,e10409_15,e10409_16,e10409_17,e10409_18,e10409_19,e10409_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan10409
