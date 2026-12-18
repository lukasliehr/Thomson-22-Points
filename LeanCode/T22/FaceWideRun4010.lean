import T22.FaceWideData4010

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs4010 : book4010.rates.valid wideWitness4010.q job4010.mesh job4010.rule := by decide +kernel
private theorem e4010_0 : Tight.layer book4010 job4010 allowance4010 0 = true := by decide +kernel
private theorem e4010_1 : Tight.layer book4010 job4010 allowance4010 1 = true := by decide +kernel
private theorem e4010_2 : Tight.layer book4010 job4010 allowance4010 2 = true := by decide +kernel
private theorem e4010_3 : Tight.layer book4010 job4010 allowance4010 3 = true := by decide +kernel
private theorem e4010_4 : Tight.layer book4010 job4010 allowance4010 4 = true := by decide +kernel
private theorem e4010_5 : Tight.layer book4010 job4010 allowance4010 5 = true := by decide +kernel
private theorem e4010_6 : Tight.layer book4010 job4010 allowance4010 6 = true := by decide +kernel
private theorem e4010_7 : Tight.layer book4010 job4010 allowance4010 7 = true := by decide +kernel
private theorem e4010_8 : Tight.layer book4010 job4010 allowance4010 8 = true := by decide +kernel
private theorem e4010_9 : Tight.layer book4010 job4010 allowance4010 9 = true := by decide +kernel
private theorem e4010_10 : Tight.layer book4010 job4010 allowance4010 10 = true := by decide +kernel
private theorem e4010_11 : Tight.layer book4010 job4010 allowance4010 11 = true := by decide +kernel
private theorem e4010_12 : Tight.layer book4010 job4010 allowance4010 12 = true := by decide +kernel
private theorem e4010_13 : Tight.layer book4010 job4010 allowance4010 13 = true := by decide +kernel
private theorem e4010_14 : Tight.layer book4010 job4010 allowance4010 14 = true := by decide +kernel
private theorem e4010_15 : Tight.layer book4010 job4010 allowance4010 15 = true := by decide +kernel
private theorem e4010_16 : Tight.layer book4010 job4010 allowance4010 16 = true := by decide +kernel
private theorem e4010_17 : Tight.layer book4010 job4010 allowance4010 17 = true := by decide +kernel
private theorem e4010_18 : Tight.layer book4010 job4010 allowance4010 18 = true := by decide +kernel
private theorem e4010_19 : Tight.layer book4010 job4010 allowance4010 19 = true := by decide +kernel
private theorem e4010_20 : Tight.layer book4010 job4010 allowance4010 20 = true := by decide +kernel

theorem scan4010 : Tight.Scan book4010 job4010 allowance4010 :=
  ⟨e4010_0,e4010_1,e4010_2,e4010_3,e4010_4,e4010_5,e4010_6,e4010_7,e4010_8,e4010_9,e4010_10,e4010_11,e4010_12,e4010_13,e4010_14,e4010_15,e4010_16,e4010_17,e4010_18,e4010_19,e4010_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan4010
