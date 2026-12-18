import T22.FaceWideData452

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs452 : book452.rates.valid wideWitness452.q job452.mesh job452.rule := by decide +kernel
private theorem e452_0 : Tight.layer book452 job452 allowance452 0 = true := by decide +kernel
private theorem e452_1 : Tight.layer book452 job452 allowance452 1 = true := by decide +kernel
private theorem e452_2 : Tight.layer book452 job452 allowance452 2 = true := by decide +kernel
private theorem e452_3 : Tight.layer book452 job452 allowance452 3 = true := by decide +kernel
private theorem e452_4 : Tight.layer book452 job452 allowance452 4 = true := by decide +kernel
private theorem e452_5 : Tight.layer book452 job452 allowance452 5 = true := by decide +kernel
private theorem e452_6 : Tight.layer book452 job452 allowance452 6 = true := by decide +kernel
private theorem e452_7 : Tight.layer book452 job452 allowance452 7 = true := by decide +kernel
private theorem e452_8 : Tight.layer book452 job452 allowance452 8 = true := by decide +kernel
private theorem e452_9 : Tight.layer book452 job452 allowance452 9 = true := by decide +kernel
private theorem e452_10 : Tight.layer book452 job452 allowance452 10 = true := by decide +kernel
private theorem e452_11 : Tight.layer book452 job452 allowance452 11 = true := by decide +kernel
private theorem e452_12 : Tight.layer book452 job452 allowance452 12 = true := by decide +kernel
private theorem e452_13 : Tight.layer book452 job452 allowance452 13 = true := by decide +kernel
private theorem e452_14 : Tight.layer book452 job452 allowance452 14 = true := by decide +kernel
private theorem e452_15 : Tight.layer book452 job452 allowance452 15 = true := by decide +kernel
private theorem e452_16 : Tight.layer book452 job452 allowance452 16 = true := by decide +kernel
private theorem e452_17 : Tight.layer book452 job452 allowance452 17 = true := by decide +kernel
private theorem e452_18 : Tight.layer book452 job452 allowance452 18 = true := by decide +kernel
private theorem e452_19 : Tight.layer book452 job452 allowance452 19 = true := by decide +kernel
private theorem e452_20 : Tight.layer book452 job452 allowance452 20 = true := by decide +kernel

theorem scan452 : Tight.Scan book452 job452 allowance452 :=
  ⟨e452_0,e452_1,e452_2,e452_3,e452_4,e452_5,e452_6,e452_7,e452_8,e452_9,e452_10,e452_11,e452_12,e452_13,e452_14,e452_15,e452_16,e452_17,e452_18,e452_19,e452_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan452
