import T22.FaceWideData6804

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs6804 : book6804.rates.valid wideWitness6804.q job6804.mesh job6804.rule := by decide +kernel
private theorem e6804_0 : Tight.layer book6804 job6804 allowance6804 0 = true := by decide +kernel
private theorem e6804_1 : Tight.layer book6804 job6804 allowance6804 1 = true := by decide +kernel
private theorem e6804_2 : Tight.layer book6804 job6804 allowance6804 2 = true := by decide +kernel
private theorem e6804_3 : Tight.layer book6804 job6804 allowance6804 3 = true := by decide +kernel
private theorem e6804_4 : Tight.layer book6804 job6804 allowance6804 4 = true := by decide +kernel
private theorem e6804_5 : Tight.layer book6804 job6804 allowance6804 5 = true := by decide +kernel
private theorem e6804_6 : Tight.layer book6804 job6804 allowance6804 6 = true := by decide +kernel
private theorem e6804_7 : Tight.layer book6804 job6804 allowance6804 7 = true := by decide +kernel
private theorem e6804_8 : Tight.layer book6804 job6804 allowance6804 8 = true := by decide +kernel
private theorem e6804_9 : Tight.layer book6804 job6804 allowance6804 9 = true := by decide +kernel
private theorem e6804_10 : Tight.layer book6804 job6804 allowance6804 10 = true := by decide +kernel
private theorem e6804_11 : Tight.layer book6804 job6804 allowance6804 11 = true := by decide +kernel
private theorem e6804_12 : Tight.layer book6804 job6804 allowance6804 12 = true := by decide +kernel
private theorem e6804_13 : Tight.layer book6804 job6804 allowance6804 13 = true := by decide +kernel
private theorem e6804_14 : Tight.layer book6804 job6804 allowance6804 14 = true := by decide +kernel
private theorem e6804_15 : Tight.layer book6804 job6804 allowance6804 15 = true := by decide +kernel
private theorem e6804_16 : Tight.layer book6804 job6804 allowance6804 16 = true := by decide +kernel
private theorem e6804_17 : Tight.layer book6804 job6804 allowance6804 17 = true := by decide +kernel
private theorem e6804_18 : Tight.layer book6804 job6804 allowance6804 18 = true := by decide +kernel
private theorem e6804_19 : Tight.layer book6804 job6804 allowance6804 19 = true := by decide +kernel
private theorem e6804_20 : Tight.layer book6804 job6804 allowance6804 20 = true := by decide +kernel

theorem scan6804 : Tight.Scan book6804 job6804 allowance6804 :=
  ⟨e6804_0,e6804_1,e6804_2,e6804_3,e6804_4,e6804_5,e6804_6,e6804_7,e6804_8,e6804_9,e6804_10,e6804_11,e6804_12,e6804_13,e6804_14,e6804_15,e6804_16,e6804_17,e6804_18,e6804_19,e6804_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan6804
