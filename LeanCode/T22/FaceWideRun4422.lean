import T22.FaceWideData4422

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs4422 : book4422.rates.valid wideWitness4422.q job4422.mesh job4422.rule := by decide +kernel
private theorem e4422_0 : Tight.layer book4422 job4422 allowance4422 0 = true := by decide +kernel
private theorem e4422_1 : Tight.layer book4422 job4422 allowance4422 1 = true := by decide +kernel
private theorem e4422_2 : Tight.layer book4422 job4422 allowance4422 2 = true := by decide +kernel
private theorem e4422_3 : Tight.layer book4422 job4422 allowance4422 3 = true := by decide +kernel
private theorem e4422_4 : Tight.layer book4422 job4422 allowance4422 4 = true := by decide +kernel
private theorem e4422_5 : Tight.layer book4422 job4422 allowance4422 5 = true := by decide +kernel
private theorem e4422_6 : Tight.layer book4422 job4422 allowance4422 6 = true := by decide +kernel
private theorem e4422_7 : Tight.layer book4422 job4422 allowance4422 7 = true := by decide +kernel
private theorem e4422_8 : Tight.layer book4422 job4422 allowance4422 8 = true := by decide +kernel
private theorem e4422_9 : Tight.layer book4422 job4422 allowance4422 9 = true := by decide +kernel
private theorem e4422_10 : Tight.layer book4422 job4422 allowance4422 10 = true := by decide +kernel
private theorem e4422_11 : Tight.layer book4422 job4422 allowance4422 11 = true := by decide +kernel
private theorem e4422_12 : Tight.layer book4422 job4422 allowance4422 12 = true := by decide +kernel
private theorem e4422_13 : Tight.layer book4422 job4422 allowance4422 13 = true := by decide +kernel
private theorem e4422_14 : Tight.layer book4422 job4422 allowance4422 14 = true := by decide +kernel
private theorem e4422_15 : Tight.layer book4422 job4422 allowance4422 15 = true := by decide +kernel
private theorem e4422_16 : Tight.layer book4422 job4422 allowance4422 16 = true := by decide +kernel
private theorem e4422_17 : Tight.layer book4422 job4422 allowance4422 17 = true := by decide +kernel
private theorem e4422_18 : Tight.layer book4422 job4422 allowance4422 18 = true := by decide +kernel
private theorem e4422_19 : Tight.layer book4422 job4422 allowance4422 19 = true := by decide +kernel
private theorem e4422_20 : Tight.layer book4422 job4422 allowance4422 20 = true := by decide +kernel

theorem scan4422 : Tight.Scan book4422 job4422 allowance4422 :=
  ⟨e4422_0,e4422_1,e4422_2,e4422_3,e4422_4,e4422_5,e4422_6,e4422_7,e4422_8,e4422_9,e4422_10,e4422_11,e4422_12,e4422_13,e4422_14,e4422_15,e4422_16,e4422_17,e4422_18,e4422_19,e4422_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan4422
