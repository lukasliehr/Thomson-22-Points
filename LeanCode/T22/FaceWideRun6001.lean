import T22.FaceWideData6001

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs6001 : book6001.rates.valid wideWitness6001.q job6001.mesh job6001.rule := by decide +kernel
private theorem e6001_0 : Tight.layer book6001 job6001 allowance6001 0 = true := by decide +kernel
private theorem e6001_1 : Tight.layer book6001 job6001 allowance6001 1 = true := by decide +kernel
private theorem e6001_2 : Tight.layer book6001 job6001 allowance6001 2 = true := by decide +kernel
private theorem e6001_3 : Tight.layer book6001 job6001 allowance6001 3 = true := by decide +kernel
private theorem e6001_4 : Tight.layer book6001 job6001 allowance6001 4 = true := by decide +kernel
private theorem e6001_5 : Tight.layer book6001 job6001 allowance6001 5 = true := by decide +kernel
private theorem e6001_6 : Tight.layer book6001 job6001 allowance6001 6 = true := by decide +kernel
private theorem e6001_7 : Tight.layer book6001 job6001 allowance6001 7 = true := by decide +kernel
private theorem e6001_8 : Tight.layer book6001 job6001 allowance6001 8 = true := by decide +kernel
private theorem e6001_9 : Tight.layer book6001 job6001 allowance6001 9 = true := by decide +kernel
private theorem e6001_10 : Tight.layer book6001 job6001 allowance6001 10 = true := by decide +kernel
private theorem e6001_11 : Tight.layer book6001 job6001 allowance6001 11 = true := by decide +kernel
private theorem e6001_12 : Tight.layer book6001 job6001 allowance6001 12 = true := by decide +kernel
private theorem e6001_13 : Tight.layer book6001 job6001 allowance6001 13 = true := by decide +kernel
private theorem e6001_14 : Tight.layer book6001 job6001 allowance6001 14 = true := by decide +kernel
private theorem e6001_15 : Tight.layer book6001 job6001 allowance6001 15 = true := by decide +kernel
private theorem e6001_16 : Tight.layer book6001 job6001 allowance6001 16 = true := by decide +kernel
private theorem e6001_17 : Tight.layer book6001 job6001 allowance6001 17 = true := by decide +kernel
private theorem e6001_18 : Tight.layer book6001 job6001 allowance6001 18 = true := by decide +kernel
private theorem e6001_19 : Tight.layer book6001 job6001 allowance6001 19 = true := by decide +kernel
private theorem e6001_20 : Tight.layer book6001 job6001 allowance6001 20 = true := by decide +kernel

theorem scan6001 : Tight.Scan book6001 job6001 allowance6001 :=
  ⟨e6001_0,e6001_1,e6001_2,e6001_3,e6001_4,e6001_5,e6001_6,e6001_7,e6001_8,e6001_9,e6001_10,e6001_11,e6001_12,e6001_13,e6001_14,e6001_15,e6001_16,e6001_17,e6001_18,e6001_19,e6001_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan6001
