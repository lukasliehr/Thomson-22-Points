import T22.FaceWideData6018

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs6018 : book6018.rates.valid wideWitness6018.q job6018.mesh job6018.rule := by decide +kernel
private theorem e6018_0 : Tight.layer book6018 job6018 allowance6018 0 = true := by decide +kernel
private theorem e6018_1 : Tight.layer book6018 job6018 allowance6018 1 = true := by decide +kernel
private theorem e6018_2 : Tight.layer book6018 job6018 allowance6018 2 = true := by decide +kernel
private theorem e6018_3 : Tight.layer book6018 job6018 allowance6018 3 = true := by decide +kernel
private theorem e6018_4 : Tight.layer book6018 job6018 allowance6018 4 = true := by decide +kernel
private theorem e6018_5 : Tight.layer book6018 job6018 allowance6018 5 = true := by decide +kernel
private theorem e6018_6 : Tight.layer book6018 job6018 allowance6018 6 = true := by decide +kernel
private theorem e6018_7 : Tight.layer book6018 job6018 allowance6018 7 = true := by decide +kernel
private theorem e6018_8 : Tight.layer book6018 job6018 allowance6018 8 = true := by decide +kernel
private theorem e6018_9 : Tight.layer book6018 job6018 allowance6018 9 = true := by decide +kernel
private theorem e6018_10 : Tight.layer book6018 job6018 allowance6018 10 = true := by decide +kernel
private theorem e6018_11 : Tight.layer book6018 job6018 allowance6018 11 = true := by decide +kernel
private theorem e6018_12 : Tight.layer book6018 job6018 allowance6018 12 = true := by decide +kernel
private theorem e6018_13 : Tight.layer book6018 job6018 allowance6018 13 = true := by decide +kernel
private theorem e6018_14 : Tight.layer book6018 job6018 allowance6018 14 = true := by decide +kernel
private theorem e6018_15 : Tight.layer book6018 job6018 allowance6018 15 = true := by decide +kernel
private theorem e6018_16 : Tight.layer book6018 job6018 allowance6018 16 = true := by decide +kernel
private theorem e6018_17 : Tight.layer book6018 job6018 allowance6018 17 = true := by decide +kernel
private theorem e6018_18 : Tight.layer book6018 job6018 allowance6018 18 = true := by decide +kernel
private theorem e6018_19 : Tight.layer book6018 job6018 allowance6018 19 = true := by decide +kernel
private theorem e6018_20 : Tight.layer book6018 job6018 allowance6018 20 = true := by decide +kernel

theorem scan6018 : Tight.Scan book6018 job6018 allowance6018 :=
  ⟨e6018_0,e6018_1,e6018_2,e6018_3,e6018_4,e6018_5,e6018_6,e6018_7,e6018_8,e6018_9,e6018_10,e6018_11,e6018_12,e6018_13,e6018_14,e6018_15,e6018_16,e6018_17,e6018_18,e6018_19,e6018_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan6018
