import T22.FaceWideData10329

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs10329 : book10329.rates.valid wideWitness10329.q job10329.mesh job10329.rule := by decide +kernel
private theorem e10329_0 : Tight.layer book10329 job10329 allowance10329 0 = true := by decide +kernel
private theorem e10329_1 : Tight.layer book10329 job10329 allowance10329 1 = true := by decide +kernel
private theorem e10329_2 : Tight.layer book10329 job10329 allowance10329 2 = true := by decide +kernel
private theorem e10329_3 : Tight.layer book10329 job10329 allowance10329 3 = true := by decide +kernel
private theorem e10329_4 : Tight.layer book10329 job10329 allowance10329 4 = true := by decide +kernel
private theorem e10329_5 : Tight.layer book10329 job10329 allowance10329 5 = true := by decide +kernel
private theorem e10329_6 : Tight.layer book10329 job10329 allowance10329 6 = true := by decide +kernel
private theorem e10329_7 : Tight.layer book10329 job10329 allowance10329 7 = true := by decide +kernel
private theorem e10329_8 : Tight.layer book10329 job10329 allowance10329 8 = true := by decide +kernel
private theorem e10329_9 : Tight.layer book10329 job10329 allowance10329 9 = true := by decide +kernel
private theorem e10329_10 : Tight.layer book10329 job10329 allowance10329 10 = true := by decide +kernel
private theorem e10329_11 : Tight.layer book10329 job10329 allowance10329 11 = true := by decide +kernel
private theorem e10329_12 : Tight.layer book10329 job10329 allowance10329 12 = true := by decide +kernel
private theorem e10329_13 : Tight.layer book10329 job10329 allowance10329 13 = true := by decide +kernel
private theorem e10329_14 : Tight.layer book10329 job10329 allowance10329 14 = true := by decide +kernel
private theorem e10329_15 : Tight.layer book10329 job10329 allowance10329 15 = true := by decide +kernel
private theorem e10329_16 : Tight.layer book10329 job10329 allowance10329 16 = true := by decide +kernel
private theorem e10329_17 : Tight.layer book10329 job10329 allowance10329 17 = true := by decide +kernel
private theorem e10329_18 : Tight.layer book10329 job10329 allowance10329 18 = true := by decide +kernel
private theorem e10329_19 : Tight.layer book10329 job10329 allowance10329 19 = true := by decide +kernel
private theorem e10329_20 : Tight.layer book10329 job10329 allowance10329 20 = true := by decide +kernel

theorem scan10329 : Tight.Scan book10329 job10329 allowance10329 :=
  ⟨e10329_0,e10329_1,e10329_2,e10329_3,e10329_4,e10329_5,e10329_6,e10329_7,e10329_8,e10329_9,e10329_10,e10329_11,e10329_12,e10329_13,e10329_14,e10329_15,e10329_16,e10329_17,e10329_18,e10329_19,e10329_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan10329
