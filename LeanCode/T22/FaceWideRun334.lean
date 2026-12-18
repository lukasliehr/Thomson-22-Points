import T22.FaceWideData334

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs334 : book334.rates.valid wideWitness334.q job334.mesh job334.rule := by decide +kernel
private theorem e334_0 : Tight.layer book334 job334 allowance334 0 = true := by decide +kernel
private theorem e334_1 : Tight.layer book334 job334 allowance334 1 = true := by decide +kernel
private theorem e334_2 : Tight.layer book334 job334 allowance334 2 = true := by decide +kernel
private theorem e334_3 : Tight.layer book334 job334 allowance334 3 = true := by decide +kernel
private theorem e334_4 : Tight.layer book334 job334 allowance334 4 = true := by decide +kernel
private theorem e334_5 : Tight.layer book334 job334 allowance334 5 = true := by decide +kernel
private theorem e334_6 : Tight.layer book334 job334 allowance334 6 = true := by decide +kernel
private theorem e334_7 : Tight.layer book334 job334 allowance334 7 = true := by decide +kernel
private theorem e334_8 : Tight.layer book334 job334 allowance334 8 = true := by decide +kernel
private theorem e334_9 : Tight.layer book334 job334 allowance334 9 = true := by decide +kernel
private theorem e334_10 : Tight.layer book334 job334 allowance334 10 = true := by decide +kernel
private theorem e334_11 : Tight.layer book334 job334 allowance334 11 = true := by decide +kernel
private theorem e334_12 : Tight.layer book334 job334 allowance334 12 = true := by decide +kernel
private theorem e334_13 : Tight.layer book334 job334 allowance334 13 = true := by decide +kernel
private theorem e334_14 : Tight.layer book334 job334 allowance334 14 = true := by decide +kernel
private theorem e334_15 : Tight.layer book334 job334 allowance334 15 = true := by decide +kernel
private theorem e334_16 : Tight.layer book334 job334 allowance334 16 = true := by decide +kernel
private theorem e334_17 : Tight.layer book334 job334 allowance334 17 = true := by decide +kernel
private theorem e334_18 : Tight.layer book334 job334 allowance334 18 = true := by decide +kernel
private theorem e334_19 : Tight.layer book334 job334 allowance334 19 = true := by decide +kernel
private theorem e334_20 : Tight.layer book334 job334 allowance334 20 = true := by decide +kernel

theorem scan334 : Tight.Scan book334 job334 allowance334 :=
  ⟨e334_0,e334_1,e334_2,e334_3,e334_4,e334_5,e334_6,e334_7,e334_8,e334_9,e334_10,e334_11,e334_12,e334_13,e334_14,e334_15,e334_16,e334_17,e334_18,e334_19,e334_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan334
