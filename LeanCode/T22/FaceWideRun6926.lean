import T22.FaceWideData6926

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs6926 : book6926.rates.valid wideWitness6926.q job6926.mesh job6926.rule := by decide +kernel
private theorem e6926_0 : Tight.layer book6926 job6926 allowance6926 0 = true := by decide +kernel
private theorem e6926_1 : Tight.layer book6926 job6926 allowance6926 1 = true := by decide +kernel
private theorem e6926_2 : Tight.layer book6926 job6926 allowance6926 2 = true := by decide +kernel
private theorem e6926_3 : Tight.layer book6926 job6926 allowance6926 3 = true := by decide +kernel
private theorem e6926_4 : Tight.layer book6926 job6926 allowance6926 4 = true := by decide +kernel
private theorem e6926_5 : Tight.layer book6926 job6926 allowance6926 5 = true := by decide +kernel
private theorem e6926_6 : Tight.layer book6926 job6926 allowance6926 6 = true := by decide +kernel
private theorem e6926_7 : Tight.layer book6926 job6926 allowance6926 7 = true := by decide +kernel
private theorem e6926_8 : Tight.layer book6926 job6926 allowance6926 8 = true := by decide +kernel
private theorem e6926_9 : Tight.layer book6926 job6926 allowance6926 9 = true := by decide +kernel
private theorem e6926_10 : Tight.layer book6926 job6926 allowance6926 10 = true := by decide +kernel
private theorem e6926_11 : Tight.layer book6926 job6926 allowance6926 11 = true := by decide +kernel
private theorem e6926_12 : Tight.layer book6926 job6926 allowance6926 12 = true := by decide +kernel
private theorem e6926_13 : Tight.layer book6926 job6926 allowance6926 13 = true := by decide +kernel
private theorem e6926_14 : Tight.layer book6926 job6926 allowance6926 14 = true := by decide +kernel
private theorem e6926_15 : Tight.layer book6926 job6926 allowance6926 15 = true := by decide +kernel
private theorem e6926_16 : Tight.layer book6926 job6926 allowance6926 16 = true := by decide +kernel
private theorem e6926_17 : Tight.layer book6926 job6926 allowance6926 17 = true := by decide +kernel
private theorem e6926_18 : Tight.layer book6926 job6926 allowance6926 18 = true := by decide +kernel
private theorem e6926_19 : Tight.layer book6926 job6926 allowance6926 19 = true := by decide +kernel
private theorem e6926_20 : Tight.layer book6926 job6926 allowance6926 20 = true := by decide +kernel

theorem scan6926 : Tight.Scan book6926 job6926 allowance6926 :=
  ⟨e6926_0,e6926_1,e6926_2,e6926_3,e6926_4,e6926_5,e6926_6,e6926_7,e6926_8,e6926_9,e6926_10,e6926_11,e6926_12,e6926_13,e6926_14,e6926_15,e6926_16,e6926_17,e6926_18,e6926_19,e6926_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan6926
