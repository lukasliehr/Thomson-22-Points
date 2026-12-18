import T22.FaceWideData6028

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs6028 : book6028.rates.valid wideWitness6028.q job6028.mesh job6028.rule := by decide +kernel
private theorem e6028_0 : Tight.layer book6028 job6028 allowance6028 0 = true := by decide +kernel
private theorem e6028_1 : Tight.layer book6028 job6028 allowance6028 1 = true := by decide +kernel
private theorem e6028_2 : Tight.layer book6028 job6028 allowance6028 2 = true := by decide +kernel
private theorem e6028_3 : Tight.layer book6028 job6028 allowance6028 3 = true := by decide +kernel
private theorem e6028_4 : Tight.layer book6028 job6028 allowance6028 4 = true := by decide +kernel
private theorem e6028_5 : Tight.layer book6028 job6028 allowance6028 5 = true := by decide +kernel
private theorem e6028_6 : Tight.layer book6028 job6028 allowance6028 6 = true := by decide +kernel
private theorem e6028_7 : Tight.layer book6028 job6028 allowance6028 7 = true := by decide +kernel
private theorem e6028_8 : Tight.layer book6028 job6028 allowance6028 8 = true := by decide +kernel
private theorem e6028_9 : Tight.layer book6028 job6028 allowance6028 9 = true := by decide +kernel
private theorem e6028_10 : Tight.layer book6028 job6028 allowance6028 10 = true := by decide +kernel
private theorem e6028_11 : Tight.layer book6028 job6028 allowance6028 11 = true := by decide +kernel
private theorem e6028_12 : Tight.layer book6028 job6028 allowance6028 12 = true := by decide +kernel
private theorem e6028_13 : Tight.layer book6028 job6028 allowance6028 13 = true := by decide +kernel
private theorem e6028_14 : Tight.layer book6028 job6028 allowance6028 14 = true := by decide +kernel
private theorem e6028_15 : Tight.layer book6028 job6028 allowance6028 15 = true := by decide +kernel
private theorem e6028_16 : Tight.layer book6028 job6028 allowance6028 16 = true := by decide +kernel
private theorem e6028_17 : Tight.layer book6028 job6028 allowance6028 17 = true := by decide +kernel
private theorem e6028_18 : Tight.layer book6028 job6028 allowance6028 18 = true := by decide +kernel
private theorem e6028_19 : Tight.layer book6028 job6028 allowance6028 19 = true := by decide +kernel
private theorem e6028_20 : Tight.layer book6028 job6028 allowance6028 20 = true := by decide +kernel

theorem scan6028 : Tight.Scan book6028 job6028 allowance6028 :=
  ⟨e6028_0,e6028_1,e6028_2,e6028_3,e6028_4,e6028_5,e6028_6,e6028_7,e6028_8,e6028_9,e6028_10,e6028_11,e6028_12,e6028_13,e6028_14,e6028_15,e6028_16,e6028_17,e6028_18,e6028_19,e6028_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan6028
