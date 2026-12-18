import T22.FaceWideData457

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs457 : book457.rates.valid wideWitness457.q job457.mesh job457.rule := by decide +kernel
private theorem e457_0 : Tight.layer book457 job457 allowance457 0 = true := by decide +kernel
private theorem e457_1 : Tight.layer book457 job457 allowance457 1 = true := by decide +kernel
private theorem e457_2 : Tight.layer book457 job457 allowance457 2 = true := by decide +kernel
private theorem e457_3 : Tight.layer book457 job457 allowance457 3 = true := by decide +kernel
private theorem e457_4 : Tight.layer book457 job457 allowance457 4 = true := by decide +kernel
private theorem e457_5 : Tight.layer book457 job457 allowance457 5 = true := by decide +kernel
private theorem e457_6 : Tight.layer book457 job457 allowance457 6 = true := by decide +kernel
private theorem e457_7 : Tight.layer book457 job457 allowance457 7 = true := by decide +kernel
private theorem e457_8 : Tight.layer book457 job457 allowance457 8 = true := by decide +kernel
private theorem e457_9 : Tight.layer book457 job457 allowance457 9 = true := by decide +kernel
private theorem e457_10 : Tight.layer book457 job457 allowance457 10 = true := by decide +kernel
private theorem e457_11 : Tight.layer book457 job457 allowance457 11 = true := by decide +kernel
private theorem e457_12 : Tight.layer book457 job457 allowance457 12 = true := by decide +kernel
private theorem e457_13 : Tight.layer book457 job457 allowance457 13 = true := by decide +kernel
private theorem e457_14 : Tight.layer book457 job457 allowance457 14 = true := by decide +kernel
private theorem e457_15 : Tight.layer book457 job457 allowance457 15 = true := by decide +kernel
private theorem e457_16 : Tight.layer book457 job457 allowance457 16 = true := by decide +kernel
private theorem e457_17 : Tight.layer book457 job457 allowance457 17 = true := by decide +kernel
private theorem e457_18 : Tight.layer book457 job457 allowance457 18 = true := by decide +kernel
private theorem e457_19 : Tight.layer book457 job457 allowance457 19 = true := by decide +kernel
private theorem e457_20 : Tight.layer book457 job457 allowance457 20 = true := by decide +kernel

theorem scan457 : Tight.Scan book457 job457 allowance457 :=
  ⟨e457_0,e457_1,e457_2,e457_3,e457_4,e457_5,e457_6,e457_7,e457_8,e457_9,e457_10,e457_11,e457_12,e457_13,e457_14,e457_15,e457_16,e457_17,e457_18,e457_19,e457_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan457
