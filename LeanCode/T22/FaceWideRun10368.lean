import T22.FaceWideData10368

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs10368 : book10368.rates.valid wideWitness10368.q job10368.mesh job10368.rule := by decide +kernel
private theorem e10368_0 : Tight.layer book10368 job10368 allowance10368 0 = true := by decide +kernel
private theorem e10368_1 : Tight.layer book10368 job10368 allowance10368 1 = true := by decide +kernel
private theorem e10368_2 : Tight.layer book10368 job10368 allowance10368 2 = true := by decide +kernel
private theorem e10368_3 : Tight.layer book10368 job10368 allowance10368 3 = true := by decide +kernel
private theorem e10368_4 : Tight.layer book10368 job10368 allowance10368 4 = true := by decide +kernel
private theorem e10368_5 : Tight.layer book10368 job10368 allowance10368 5 = true := by decide +kernel
private theorem e10368_6 : Tight.layer book10368 job10368 allowance10368 6 = true := by decide +kernel
private theorem e10368_7 : Tight.layer book10368 job10368 allowance10368 7 = true := by decide +kernel
private theorem e10368_8 : Tight.layer book10368 job10368 allowance10368 8 = true := by decide +kernel
private theorem e10368_9 : Tight.layer book10368 job10368 allowance10368 9 = true := by decide +kernel
private theorem e10368_10 : Tight.layer book10368 job10368 allowance10368 10 = true := by decide +kernel
private theorem e10368_11 : Tight.layer book10368 job10368 allowance10368 11 = true := by decide +kernel
private theorem e10368_12 : Tight.layer book10368 job10368 allowance10368 12 = true := by decide +kernel
private theorem e10368_13 : Tight.layer book10368 job10368 allowance10368 13 = true := by decide +kernel
private theorem e10368_14 : Tight.layer book10368 job10368 allowance10368 14 = true := by decide +kernel
private theorem e10368_15 : Tight.layer book10368 job10368 allowance10368 15 = true := by decide +kernel
private theorem e10368_16 : Tight.layer book10368 job10368 allowance10368 16 = true := by decide +kernel
private theorem e10368_17 : Tight.layer book10368 job10368 allowance10368 17 = true := by decide +kernel
private theorem e10368_18 : Tight.layer book10368 job10368 allowance10368 18 = true := by decide +kernel
private theorem e10368_19 : Tight.layer book10368 job10368 allowance10368 19 = true := by decide +kernel
private theorem e10368_20 : Tight.layer book10368 job10368 allowance10368 20 = true := by decide +kernel

theorem scan10368 : Tight.Scan book10368 job10368 allowance10368 :=
  ⟨e10368_0,e10368_1,e10368_2,e10368_3,e10368_4,e10368_5,e10368_6,e10368_7,e10368_8,e10368_9,e10368_10,e10368_11,e10368_12,e10368_13,e10368_14,e10368_15,e10368_16,e10368_17,e10368_18,e10368_19,e10368_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan10368
