import T22.FaceWideData4012

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs4012 : book4012.rates.valid wideWitness4012.q job4012.mesh job4012.rule := by decide +kernel
private theorem e4012_0 : Tight.layer book4012 job4012 allowance4012 0 = true := by decide +kernel
private theorem e4012_1 : Tight.layer book4012 job4012 allowance4012 1 = true := by decide +kernel
private theorem e4012_2 : Tight.layer book4012 job4012 allowance4012 2 = true := by decide +kernel
private theorem e4012_3 : Tight.layer book4012 job4012 allowance4012 3 = true := by decide +kernel
private theorem e4012_4 : Tight.layer book4012 job4012 allowance4012 4 = true := by decide +kernel
private theorem e4012_5 : Tight.layer book4012 job4012 allowance4012 5 = true := by decide +kernel
private theorem e4012_6 : Tight.layer book4012 job4012 allowance4012 6 = true := by decide +kernel
private theorem e4012_7 : Tight.layer book4012 job4012 allowance4012 7 = true := by decide +kernel
private theorem e4012_8 : Tight.layer book4012 job4012 allowance4012 8 = true := by decide +kernel
private theorem e4012_9 : Tight.layer book4012 job4012 allowance4012 9 = true := by decide +kernel
private theorem e4012_10 : Tight.layer book4012 job4012 allowance4012 10 = true := by decide +kernel
private theorem e4012_11 : Tight.layer book4012 job4012 allowance4012 11 = true := by decide +kernel
private theorem e4012_12 : Tight.layer book4012 job4012 allowance4012 12 = true := by decide +kernel
private theorem e4012_13 : Tight.layer book4012 job4012 allowance4012 13 = true := by decide +kernel
private theorem e4012_14 : Tight.layer book4012 job4012 allowance4012 14 = true := by decide +kernel
private theorem e4012_15 : Tight.layer book4012 job4012 allowance4012 15 = true := by decide +kernel
private theorem e4012_16 : Tight.layer book4012 job4012 allowance4012 16 = true := by decide +kernel
private theorem e4012_17 : Tight.layer book4012 job4012 allowance4012 17 = true := by decide +kernel
private theorem e4012_18 : Tight.layer book4012 job4012 allowance4012 18 = true := by decide +kernel
private theorem e4012_19 : Tight.layer book4012 job4012 allowance4012 19 = true := by decide +kernel
private theorem e4012_20 : Tight.layer book4012 job4012 allowance4012 20 = true := by decide +kernel

theorem scan4012 : Tight.Scan book4012 job4012 allowance4012 :=
  ⟨e4012_0,e4012_1,e4012_2,e4012_3,e4012_4,e4012_5,e4012_6,e4012_7,e4012_8,e4012_9,e4012_10,e4012_11,e4012_12,e4012_13,e4012_14,e4012_15,e4012_16,e4012_17,e4012_18,e4012_19,e4012_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan4012
