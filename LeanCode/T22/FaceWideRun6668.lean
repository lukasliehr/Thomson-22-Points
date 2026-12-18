import T22.FaceWideData6668

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs6668 : book6668.rates.valid wideWitness6668.q job6668.mesh job6668.rule := by decide +kernel
private theorem e6668_0 : Tight.layer book6668 job6668 allowance6668 0 = true := by decide +kernel
private theorem e6668_1 : Tight.layer book6668 job6668 allowance6668 1 = true := by decide +kernel
private theorem e6668_2 : Tight.layer book6668 job6668 allowance6668 2 = true := by decide +kernel
private theorem e6668_3 : Tight.layer book6668 job6668 allowance6668 3 = true := by decide +kernel
private theorem e6668_4 : Tight.layer book6668 job6668 allowance6668 4 = true := by decide +kernel
private theorem e6668_5 : Tight.layer book6668 job6668 allowance6668 5 = true := by decide +kernel
private theorem e6668_6 : Tight.layer book6668 job6668 allowance6668 6 = true := by decide +kernel
private theorem e6668_7 : Tight.layer book6668 job6668 allowance6668 7 = true := by decide +kernel
private theorem e6668_8 : Tight.layer book6668 job6668 allowance6668 8 = true := by decide +kernel
private theorem e6668_9 : Tight.layer book6668 job6668 allowance6668 9 = true := by decide +kernel
private theorem e6668_10 : Tight.layer book6668 job6668 allowance6668 10 = true := by decide +kernel
private theorem e6668_11 : Tight.layer book6668 job6668 allowance6668 11 = true := by decide +kernel
private theorem e6668_12 : Tight.layer book6668 job6668 allowance6668 12 = true := by decide +kernel
private theorem e6668_13 : Tight.layer book6668 job6668 allowance6668 13 = true := by decide +kernel
private theorem e6668_14 : Tight.layer book6668 job6668 allowance6668 14 = true := by decide +kernel
private theorem e6668_15 : Tight.layer book6668 job6668 allowance6668 15 = true := by decide +kernel
private theorem e6668_16 : Tight.layer book6668 job6668 allowance6668 16 = true := by decide +kernel
private theorem e6668_17 : Tight.layer book6668 job6668 allowance6668 17 = true := by decide +kernel
private theorem e6668_18 : Tight.layer book6668 job6668 allowance6668 18 = true := by decide +kernel
private theorem e6668_19 : Tight.layer book6668 job6668 allowance6668 19 = true := by decide +kernel
private theorem e6668_20 : Tight.layer book6668 job6668 allowance6668 20 = true := by decide +kernel

theorem scan6668 : Tight.Scan book6668 job6668 allowance6668 :=
  ⟨e6668_0,e6668_1,e6668_2,e6668_3,e6668_4,e6668_5,e6668_6,e6668_7,e6668_8,e6668_9,e6668_10,e6668_11,e6668_12,e6668_13,e6668_14,e6668_15,e6668_16,e6668_17,e6668_18,e6668_19,e6668_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan6668
