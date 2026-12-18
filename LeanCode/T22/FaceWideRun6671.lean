import T22.FaceWideData6671

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs6671 : book6671.rates.valid wideWitness6671.q job6671.mesh job6671.rule := by decide +kernel
private theorem e6671_0 : Tight.layer book6671 job6671 allowance6671 0 = true := by decide +kernel
private theorem e6671_1 : Tight.layer book6671 job6671 allowance6671 1 = true := by decide +kernel
private theorem e6671_2 : Tight.layer book6671 job6671 allowance6671 2 = true := by decide +kernel
private theorem e6671_3 : Tight.layer book6671 job6671 allowance6671 3 = true := by decide +kernel
private theorem e6671_4 : Tight.layer book6671 job6671 allowance6671 4 = true := by decide +kernel
private theorem e6671_5 : Tight.layer book6671 job6671 allowance6671 5 = true := by decide +kernel
private theorem e6671_6 : Tight.layer book6671 job6671 allowance6671 6 = true := by decide +kernel
private theorem e6671_7 : Tight.layer book6671 job6671 allowance6671 7 = true := by decide +kernel
private theorem e6671_8 : Tight.layer book6671 job6671 allowance6671 8 = true := by decide +kernel
private theorem e6671_9 : Tight.layer book6671 job6671 allowance6671 9 = true := by decide +kernel
private theorem e6671_10 : Tight.layer book6671 job6671 allowance6671 10 = true := by decide +kernel
private theorem e6671_11 : Tight.layer book6671 job6671 allowance6671 11 = true := by decide +kernel
private theorem e6671_12 : Tight.layer book6671 job6671 allowance6671 12 = true := by decide +kernel
private theorem e6671_13 : Tight.layer book6671 job6671 allowance6671 13 = true := by decide +kernel
private theorem e6671_14 : Tight.layer book6671 job6671 allowance6671 14 = true := by decide +kernel
private theorem e6671_15 : Tight.layer book6671 job6671 allowance6671 15 = true := by decide +kernel
private theorem e6671_16 : Tight.layer book6671 job6671 allowance6671 16 = true := by decide +kernel
private theorem e6671_17 : Tight.layer book6671 job6671 allowance6671 17 = true := by decide +kernel
private theorem e6671_18 : Tight.layer book6671 job6671 allowance6671 18 = true := by decide +kernel
private theorem e6671_19 : Tight.layer book6671 job6671 allowance6671 19 = true := by decide +kernel
private theorem e6671_20 : Tight.layer book6671 job6671 allowance6671 20 = true := by decide +kernel

theorem scan6671 : Tight.Scan book6671 job6671 allowance6671 :=
  ⟨e6671_0,e6671_1,e6671_2,e6671_3,e6671_4,e6671_5,e6671_6,e6671_7,e6671_8,e6671_9,e6671_10,e6671_11,e6671_12,e6671_13,e6671_14,e6671_15,e6671_16,e6671_17,e6671_18,e6671_19,e6671_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan6671
