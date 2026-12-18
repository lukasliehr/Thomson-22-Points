import T22.FaceWideData6673

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs6673 : book6673.rates.valid wideWitness6673.q job6673.mesh job6673.rule := by decide +kernel
private theorem e6673_0 : Tight.layer book6673 job6673 allowance6673 0 = true := by decide +kernel
private theorem e6673_1 : Tight.layer book6673 job6673 allowance6673 1 = true := by decide +kernel
private theorem e6673_2 : Tight.layer book6673 job6673 allowance6673 2 = true := by decide +kernel
private theorem e6673_3 : Tight.layer book6673 job6673 allowance6673 3 = true := by decide +kernel
private theorem e6673_4 : Tight.layer book6673 job6673 allowance6673 4 = true := by decide +kernel
private theorem e6673_5 : Tight.layer book6673 job6673 allowance6673 5 = true := by decide +kernel
private theorem e6673_6 : Tight.layer book6673 job6673 allowance6673 6 = true := by decide +kernel
private theorem e6673_7 : Tight.layer book6673 job6673 allowance6673 7 = true := by decide +kernel
private theorem e6673_8 : Tight.layer book6673 job6673 allowance6673 8 = true := by decide +kernel
private theorem e6673_9 : Tight.layer book6673 job6673 allowance6673 9 = true := by decide +kernel
private theorem e6673_10 : Tight.layer book6673 job6673 allowance6673 10 = true := by decide +kernel
private theorem e6673_11 : Tight.layer book6673 job6673 allowance6673 11 = true := by decide +kernel
private theorem e6673_12 : Tight.layer book6673 job6673 allowance6673 12 = true := by decide +kernel
private theorem e6673_13 : Tight.layer book6673 job6673 allowance6673 13 = true := by decide +kernel
private theorem e6673_14 : Tight.layer book6673 job6673 allowance6673 14 = true := by decide +kernel
private theorem e6673_15 : Tight.layer book6673 job6673 allowance6673 15 = true := by decide +kernel
private theorem e6673_16 : Tight.layer book6673 job6673 allowance6673 16 = true := by decide +kernel
private theorem e6673_17 : Tight.layer book6673 job6673 allowance6673 17 = true := by decide +kernel
private theorem e6673_18 : Tight.layer book6673 job6673 allowance6673 18 = true := by decide +kernel
private theorem e6673_19 : Tight.layer book6673 job6673 allowance6673 19 = true := by decide +kernel
private theorem e6673_20 : Tight.layer book6673 job6673 allowance6673 20 = true := by decide +kernel

theorem scan6673 : Tight.Scan book6673 job6673 allowance6673 :=
  ⟨e6673_0,e6673_1,e6673_2,e6673_3,e6673_4,e6673_5,e6673_6,e6673_7,e6673_8,e6673_9,e6673_10,e6673_11,e6673_12,e6673_13,e6673_14,e6673_15,e6673_16,e6673_17,e6673_18,e6673_19,e6673_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan6673
