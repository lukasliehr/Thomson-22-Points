import T22.FaceWideData458

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs458 : book458.rates.valid wideWitness458.q job458.mesh job458.rule := by decide +kernel
private theorem e458_0 : Tight.layer book458 job458 allowance458 0 = true := by decide +kernel
private theorem e458_1 : Tight.layer book458 job458 allowance458 1 = true := by decide +kernel
private theorem e458_2 : Tight.layer book458 job458 allowance458 2 = true := by decide +kernel
private theorem e458_3 : Tight.layer book458 job458 allowance458 3 = true := by decide +kernel
private theorem e458_4 : Tight.layer book458 job458 allowance458 4 = true := by decide +kernel
private theorem e458_5 : Tight.layer book458 job458 allowance458 5 = true := by decide +kernel
private theorem e458_6 : Tight.layer book458 job458 allowance458 6 = true := by decide +kernel
private theorem e458_7 : Tight.layer book458 job458 allowance458 7 = true := by decide +kernel
private theorem e458_8 : Tight.layer book458 job458 allowance458 8 = true := by decide +kernel
private theorem e458_9 : Tight.layer book458 job458 allowance458 9 = true := by decide +kernel
private theorem e458_10 : Tight.layer book458 job458 allowance458 10 = true := by decide +kernel
private theorem e458_11 : Tight.layer book458 job458 allowance458 11 = true := by decide +kernel
private theorem e458_12 : Tight.layer book458 job458 allowance458 12 = true := by decide +kernel
private theorem e458_13 : Tight.layer book458 job458 allowance458 13 = true := by decide +kernel
private theorem e458_14 : Tight.layer book458 job458 allowance458 14 = true := by decide +kernel
private theorem e458_15 : Tight.layer book458 job458 allowance458 15 = true := by decide +kernel
private theorem e458_16 : Tight.layer book458 job458 allowance458 16 = true := by decide +kernel
private theorem e458_17 : Tight.layer book458 job458 allowance458 17 = true := by decide +kernel
private theorem e458_18 : Tight.layer book458 job458 allowance458 18 = true := by decide +kernel
private theorem e458_19 : Tight.layer book458 job458 allowance458 19 = true := by decide +kernel
private theorem e458_20 : Tight.layer book458 job458 allowance458 20 = true := by decide +kernel

theorem scan458 : Tight.Scan book458 job458 allowance458 :=
  ⟨e458_0,e458_1,e458_2,e458_3,e458_4,e458_5,e458_6,e458_7,e458_8,e458_9,e458_10,e458_11,e458_12,e458_13,e458_14,e458_15,e458_16,e458_17,e458_18,e458_19,e458_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan458
