import T22.FaceWideData10412

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs10412 : book10412.rates.valid wideWitness10412.q job10412.mesh job10412.rule := by decide +kernel
private theorem e10412_0 : Tight.layer book10412 job10412 allowance10412 0 = true := by decide +kernel
private theorem e10412_1 : Tight.layer book10412 job10412 allowance10412 1 = true := by decide +kernel
private theorem e10412_2 : Tight.layer book10412 job10412 allowance10412 2 = true := by decide +kernel
private theorem e10412_3 : Tight.layer book10412 job10412 allowance10412 3 = true := by decide +kernel
private theorem e10412_4 : Tight.layer book10412 job10412 allowance10412 4 = true := by decide +kernel
private theorem e10412_5 : Tight.layer book10412 job10412 allowance10412 5 = true := by decide +kernel
private theorem e10412_6 : Tight.layer book10412 job10412 allowance10412 6 = true := by decide +kernel
private theorem e10412_7 : Tight.layer book10412 job10412 allowance10412 7 = true := by decide +kernel
private theorem e10412_8 : Tight.layer book10412 job10412 allowance10412 8 = true := by decide +kernel
private theorem e10412_9 : Tight.layer book10412 job10412 allowance10412 9 = true := by decide +kernel
private theorem e10412_10 : Tight.layer book10412 job10412 allowance10412 10 = true := by decide +kernel
private theorem e10412_11 : Tight.layer book10412 job10412 allowance10412 11 = true := by decide +kernel
private theorem e10412_12 : Tight.layer book10412 job10412 allowance10412 12 = true := by decide +kernel
private theorem e10412_13 : Tight.layer book10412 job10412 allowance10412 13 = true := by decide +kernel
private theorem e10412_14 : Tight.layer book10412 job10412 allowance10412 14 = true := by decide +kernel
private theorem e10412_15 : Tight.layer book10412 job10412 allowance10412 15 = true := by decide +kernel
private theorem e10412_16 : Tight.layer book10412 job10412 allowance10412 16 = true := by decide +kernel
private theorem e10412_17 : Tight.layer book10412 job10412 allowance10412 17 = true := by decide +kernel
private theorem e10412_18 : Tight.layer book10412 job10412 allowance10412 18 = true := by decide +kernel
private theorem e10412_19 : Tight.layer book10412 job10412 allowance10412 19 = true := by decide +kernel
private theorem e10412_20 : Tight.layer book10412 job10412 allowance10412 20 = true := by decide +kernel

theorem scan10412 : Tight.Scan book10412 job10412 allowance10412 :=
  ⟨e10412_0,e10412_1,e10412_2,e10412_3,e10412_4,e10412_5,e10412_6,e10412_7,e10412_8,e10412_9,e10412_10,e10412_11,e10412_12,e10412_13,e10412_14,e10412_15,e10412_16,e10412_17,e10412_18,e10412_19,e10412_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan10412
