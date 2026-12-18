import T22.FaceWideData255

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs255 : book255.rates.valid wideWitness255.q job255.mesh job255.rule := by decide +kernel
private theorem e255_0 : Tight.layer book255 job255 allowance255 0 = true := by decide +kernel
private theorem e255_1 : Tight.layer book255 job255 allowance255 1 = true := by decide +kernel
private theorem e255_2 : Tight.layer book255 job255 allowance255 2 = true := by decide +kernel
private theorem e255_3 : Tight.layer book255 job255 allowance255 3 = true := by decide +kernel
private theorem e255_4 : Tight.layer book255 job255 allowance255 4 = true := by decide +kernel
private theorem e255_5 : Tight.layer book255 job255 allowance255 5 = true := by decide +kernel
private theorem e255_6 : Tight.layer book255 job255 allowance255 6 = true := by decide +kernel
private theorem e255_7 : Tight.layer book255 job255 allowance255 7 = true := by decide +kernel
private theorem e255_8 : Tight.layer book255 job255 allowance255 8 = true := by decide +kernel
private theorem e255_9 : Tight.layer book255 job255 allowance255 9 = true := by decide +kernel
private theorem e255_10 : Tight.layer book255 job255 allowance255 10 = true := by decide +kernel
private theorem e255_11 : Tight.layer book255 job255 allowance255 11 = true := by decide +kernel
private theorem e255_12 : Tight.layer book255 job255 allowance255 12 = true := by decide +kernel
private theorem e255_13 : Tight.layer book255 job255 allowance255 13 = true := by decide +kernel
private theorem e255_14 : Tight.layer book255 job255 allowance255 14 = true := by decide +kernel
private theorem e255_15 : Tight.layer book255 job255 allowance255 15 = true := by decide +kernel
private theorem e255_16 : Tight.layer book255 job255 allowance255 16 = true := by decide +kernel
private theorem e255_17 : Tight.layer book255 job255 allowance255 17 = true := by decide +kernel
private theorem e255_18 : Tight.layer book255 job255 allowance255 18 = true := by decide +kernel
private theorem e255_19 : Tight.layer book255 job255 allowance255 19 = true := by decide +kernel
private theorem e255_20 : Tight.layer book255 job255 allowance255 20 = true := by decide +kernel

theorem scan255 : Tight.Scan book255 job255 allowance255 :=
  ⟨e255_0,e255_1,e255_2,e255_3,e255_4,e255_5,e255_6,e255_7,e255_8,e255_9,e255_10,e255_11,e255_12,e255_13,e255_14,e255_15,e255_16,e255_17,e255_18,e255_19,e255_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan255
