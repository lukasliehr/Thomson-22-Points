import T22.FaceWideData6003

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs6003 : book6003.rates.valid wideWitness6003.q job6003.mesh job6003.rule := by decide +kernel
private theorem e6003_0 : Tight.layer book6003 job6003 allowance6003 0 = true := by decide +kernel
private theorem e6003_1 : Tight.layer book6003 job6003 allowance6003 1 = true := by decide +kernel
private theorem e6003_2 : Tight.layer book6003 job6003 allowance6003 2 = true := by decide +kernel
private theorem e6003_3 : Tight.layer book6003 job6003 allowance6003 3 = true := by decide +kernel
private theorem e6003_4 : Tight.layer book6003 job6003 allowance6003 4 = true := by decide +kernel
private theorem e6003_5 : Tight.layer book6003 job6003 allowance6003 5 = true := by decide +kernel
private theorem e6003_6 : Tight.layer book6003 job6003 allowance6003 6 = true := by decide +kernel
private theorem e6003_7 : Tight.layer book6003 job6003 allowance6003 7 = true := by decide +kernel
private theorem e6003_8 : Tight.layer book6003 job6003 allowance6003 8 = true := by decide +kernel
private theorem e6003_9 : Tight.layer book6003 job6003 allowance6003 9 = true := by decide +kernel
private theorem e6003_10 : Tight.layer book6003 job6003 allowance6003 10 = true := by decide +kernel
private theorem e6003_11 : Tight.layer book6003 job6003 allowance6003 11 = true := by decide +kernel
private theorem e6003_12 : Tight.layer book6003 job6003 allowance6003 12 = true := by decide +kernel
private theorem e6003_13 : Tight.layer book6003 job6003 allowance6003 13 = true := by decide +kernel
private theorem e6003_14 : Tight.layer book6003 job6003 allowance6003 14 = true := by decide +kernel
private theorem e6003_15 : Tight.layer book6003 job6003 allowance6003 15 = true := by decide +kernel
private theorem e6003_16 : Tight.layer book6003 job6003 allowance6003 16 = true := by decide +kernel
private theorem e6003_17 : Tight.layer book6003 job6003 allowance6003 17 = true := by decide +kernel
private theorem e6003_18 : Tight.layer book6003 job6003 allowance6003 18 = true := by decide +kernel
private theorem e6003_19 : Tight.layer book6003 job6003 allowance6003 19 = true := by decide +kernel
private theorem e6003_20 : Tight.layer book6003 job6003 allowance6003 20 = true := by decide +kernel

theorem scan6003 : Tight.Scan book6003 job6003 allowance6003 :=
  ⟨e6003_0,e6003_1,e6003_2,e6003_3,e6003_4,e6003_5,e6003_6,e6003_7,e6003_8,e6003_9,e6003_10,e6003_11,e6003_12,e6003_13,e6003_14,e6003_15,e6003_16,e6003_17,e6003_18,e6003_19,e6003_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan6003
