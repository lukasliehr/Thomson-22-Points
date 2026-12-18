import T22.FaceWideData412

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs412 : book412.rates.valid wideWitness412.q job412.mesh job412.rule := by decide +kernel
private theorem e412_0 : Tight.layer book412 job412 allowance412 0 = true := by decide +kernel
private theorem e412_1 : Tight.layer book412 job412 allowance412 1 = true := by decide +kernel
private theorem e412_2 : Tight.layer book412 job412 allowance412 2 = true := by decide +kernel
private theorem e412_3 : Tight.layer book412 job412 allowance412 3 = true := by decide +kernel
private theorem e412_4 : Tight.layer book412 job412 allowance412 4 = true := by decide +kernel
private theorem e412_5 : Tight.layer book412 job412 allowance412 5 = true := by decide +kernel
private theorem e412_6 : Tight.layer book412 job412 allowance412 6 = true := by decide +kernel
private theorem e412_7 : Tight.layer book412 job412 allowance412 7 = true := by decide +kernel
private theorem e412_8 : Tight.layer book412 job412 allowance412 8 = true := by decide +kernel
private theorem e412_9 : Tight.layer book412 job412 allowance412 9 = true := by decide +kernel
private theorem e412_10 : Tight.layer book412 job412 allowance412 10 = true := by decide +kernel
private theorem e412_11 : Tight.layer book412 job412 allowance412 11 = true := by decide +kernel
private theorem e412_12 : Tight.layer book412 job412 allowance412 12 = true := by decide +kernel
private theorem e412_13 : Tight.layer book412 job412 allowance412 13 = true := by decide +kernel
private theorem e412_14 : Tight.layer book412 job412 allowance412 14 = true := by decide +kernel
private theorem e412_15 : Tight.layer book412 job412 allowance412 15 = true := by decide +kernel
private theorem e412_16 : Tight.layer book412 job412 allowance412 16 = true := by decide +kernel
private theorem e412_17 : Tight.layer book412 job412 allowance412 17 = true := by decide +kernel
private theorem e412_18 : Tight.layer book412 job412 allowance412 18 = true := by decide +kernel
private theorem e412_19 : Tight.layer book412 job412 allowance412 19 = true := by decide +kernel
private theorem e412_20 : Tight.layer book412 job412 allowance412 20 = true := by decide +kernel

theorem scan412 : Tight.Scan book412 job412 allowance412 :=
  ⟨e412_0,e412_1,e412_2,e412_3,e412_4,e412_5,e412_6,e412_7,e412_8,e412_9,e412_10,e412_11,e412_12,e412_13,e412_14,e412_15,e412_16,e412_17,e412_18,e412_19,e412_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan412
