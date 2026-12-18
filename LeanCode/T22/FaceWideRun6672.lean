import T22.FaceWideData6672

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs6672 : book6672.rates.valid wideWitness6672.q job6672.mesh job6672.rule := by decide +kernel
private theorem e6672_0 : Tight.layer book6672 job6672 allowance6672 0 = true := by decide +kernel
private theorem e6672_1 : Tight.layer book6672 job6672 allowance6672 1 = true := by decide +kernel
private theorem e6672_2 : Tight.layer book6672 job6672 allowance6672 2 = true := by decide +kernel
private theorem e6672_3 : Tight.layer book6672 job6672 allowance6672 3 = true := by decide +kernel
private theorem e6672_4 : Tight.layer book6672 job6672 allowance6672 4 = true := by decide +kernel
private theorem e6672_5 : Tight.layer book6672 job6672 allowance6672 5 = true := by decide +kernel
private theorem e6672_6 : Tight.layer book6672 job6672 allowance6672 6 = true := by decide +kernel
private theorem e6672_7 : Tight.layer book6672 job6672 allowance6672 7 = true := by decide +kernel
private theorem e6672_8 : Tight.layer book6672 job6672 allowance6672 8 = true := by decide +kernel
private theorem e6672_9 : Tight.layer book6672 job6672 allowance6672 9 = true := by decide +kernel
private theorem e6672_10 : Tight.layer book6672 job6672 allowance6672 10 = true := by decide +kernel
private theorem e6672_11 : Tight.layer book6672 job6672 allowance6672 11 = true := by decide +kernel
private theorem e6672_12 : Tight.layer book6672 job6672 allowance6672 12 = true := by decide +kernel
private theorem e6672_13 : Tight.layer book6672 job6672 allowance6672 13 = true := by decide +kernel
private theorem e6672_14 : Tight.layer book6672 job6672 allowance6672 14 = true := by decide +kernel
private theorem e6672_15 : Tight.layer book6672 job6672 allowance6672 15 = true := by decide +kernel
private theorem e6672_16 : Tight.layer book6672 job6672 allowance6672 16 = true := by decide +kernel
private theorem e6672_17 : Tight.layer book6672 job6672 allowance6672 17 = true := by decide +kernel
private theorem e6672_18 : Tight.layer book6672 job6672 allowance6672 18 = true := by decide +kernel
private theorem e6672_19 : Tight.layer book6672 job6672 allowance6672 19 = true := by decide +kernel
private theorem e6672_20 : Tight.layer book6672 job6672 allowance6672 20 = true := by decide +kernel

theorem scan6672 : Tight.Scan book6672 job6672 allowance6672 :=
  ⟨e6672_0,e6672_1,e6672_2,e6672_3,e6672_4,e6672_5,e6672_6,e6672_7,e6672_8,e6672_9,e6672_10,e6672_11,e6672_12,e6672_13,e6672_14,e6672_15,e6672_16,e6672_17,e6672_18,e6672_19,e6672_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan6672
