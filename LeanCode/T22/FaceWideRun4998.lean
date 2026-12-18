import T22.FaceWideData4998

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs4998 : book4998.rates.valid wideWitness4998.q job4998.mesh job4998.rule := by decide +kernel
private theorem e4998_0 : Tight.layer book4998 job4998 allowance4998 0 = true := by decide +kernel
private theorem e4998_1 : Tight.layer book4998 job4998 allowance4998 1 = true := by decide +kernel
private theorem e4998_2 : Tight.layer book4998 job4998 allowance4998 2 = true := by decide +kernel
private theorem e4998_3 : Tight.layer book4998 job4998 allowance4998 3 = true := by decide +kernel
private theorem e4998_4 : Tight.layer book4998 job4998 allowance4998 4 = true := by decide +kernel
private theorem e4998_5 : Tight.layer book4998 job4998 allowance4998 5 = true := by decide +kernel
private theorem e4998_6 : Tight.layer book4998 job4998 allowance4998 6 = true := by decide +kernel
private theorem e4998_7 : Tight.layer book4998 job4998 allowance4998 7 = true := by decide +kernel
private theorem e4998_8 : Tight.layer book4998 job4998 allowance4998 8 = true := by decide +kernel
private theorem e4998_9 : Tight.layer book4998 job4998 allowance4998 9 = true := by decide +kernel
private theorem e4998_10 : Tight.layer book4998 job4998 allowance4998 10 = true := by decide +kernel
private theorem e4998_11 : Tight.layer book4998 job4998 allowance4998 11 = true := by decide +kernel
private theorem e4998_12 : Tight.layer book4998 job4998 allowance4998 12 = true := by decide +kernel
private theorem e4998_13 : Tight.layer book4998 job4998 allowance4998 13 = true := by decide +kernel
private theorem e4998_14 : Tight.layer book4998 job4998 allowance4998 14 = true := by decide +kernel
private theorem e4998_15 : Tight.layer book4998 job4998 allowance4998 15 = true := by decide +kernel
private theorem e4998_16 : Tight.layer book4998 job4998 allowance4998 16 = true := by decide +kernel
private theorem e4998_17 : Tight.layer book4998 job4998 allowance4998 17 = true := by decide +kernel
private theorem e4998_18 : Tight.layer book4998 job4998 allowance4998 18 = true := by decide +kernel
private theorem e4998_19 : Tight.layer book4998 job4998 allowance4998 19 = true := by decide +kernel
private theorem e4998_20 : Tight.layer book4998 job4998 allowance4998 20 = true := by decide +kernel

theorem scan4998 : Tight.Scan book4998 job4998 allowance4998 :=
  ⟨e4998_0,e4998_1,e4998_2,e4998_3,e4998_4,e4998_5,e4998_6,e4998_7,e4998_8,e4998_9,e4998_10,e4998_11,e4998_12,e4998_13,e4998_14,e4998_15,e4998_16,e4998_17,e4998_18,e4998_19,e4998_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan4998
