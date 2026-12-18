import T22.FaceWideData10425

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs10425 : book10425.rates.valid wideWitness10425.q job10425.mesh job10425.rule := by decide +kernel
private theorem e10425_0 : Tight.layer book10425 job10425 allowance10425 0 = true := by decide +kernel
private theorem e10425_1 : Tight.layer book10425 job10425 allowance10425 1 = true := by decide +kernel
private theorem e10425_2 : Tight.layer book10425 job10425 allowance10425 2 = true := by decide +kernel
private theorem e10425_3 : Tight.layer book10425 job10425 allowance10425 3 = true := by decide +kernel
private theorem e10425_4 : Tight.layer book10425 job10425 allowance10425 4 = true := by decide +kernel
private theorem e10425_5 : Tight.layer book10425 job10425 allowance10425 5 = true := by decide +kernel
private theorem e10425_6 : Tight.layer book10425 job10425 allowance10425 6 = true := by decide +kernel
private theorem e10425_7 : Tight.layer book10425 job10425 allowance10425 7 = true := by decide +kernel
private theorem e10425_8 : Tight.layer book10425 job10425 allowance10425 8 = true := by decide +kernel
private theorem e10425_9 : Tight.layer book10425 job10425 allowance10425 9 = true := by decide +kernel
private theorem e10425_10 : Tight.layer book10425 job10425 allowance10425 10 = true := by decide +kernel
private theorem e10425_11 : Tight.layer book10425 job10425 allowance10425 11 = true := by decide +kernel
private theorem e10425_12 : Tight.layer book10425 job10425 allowance10425 12 = true := by decide +kernel
private theorem e10425_13 : Tight.layer book10425 job10425 allowance10425 13 = true := by decide +kernel
private theorem e10425_14 : Tight.layer book10425 job10425 allowance10425 14 = true := by decide +kernel
private theorem e10425_15 : Tight.layer book10425 job10425 allowance10425 15 = true := by decide +kernel
private theorem e10425_16 : Tight.layer book10425 job10425 allowance10425 16 = true := by decide +kernel
private theorem e10425_17 : Tight.layer book10425 job10425 allowance10425 17 = true := by decide +kernel
private theorem e10425_18 : Tight.layer book10425 job10425 allowance10425 18 = true := by decide +kernel
private theorem e10425_19 : Tight.layer book10425 job10425 allowance10425 19 = true := by decide +kernel
private theorem e10425_20 : Tight.layer book10425 job10425 allowance10425 20 = true := by decide +kernel

theorem scan10425 : Tight.Scan book10425 job10425 allowance10425 :=
  ⟨e10425_0,e10425_1,e10425_2,e10425_3,e10425_4,e10425_5,e10425_6,e10425_7,e10425_8,e10425_9,e10425_10,e10425_11,e10425_12,e10425_13,e10425_14,e10425_15,e10425_16,e10425_17,e10425_18,e10425_19,e10425_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan10425
