import T22.FaceWideData460

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs460 : book460.rates.valid wideWitness460.q job460.mesh job460.rule := by decide +kernel
private theorem e460_0 : Tight.layer book460 job460 allowance460 0 = true := by decide +kernel
private theorem e460_1 : Tight.layer book460 job460 allowance460 1 = true := by decide +kernel
private theorem e460_2 : Tight.layer book460 job460 allowance460 2 = true := by decide +kernel
private theorem e460_3 : Tight.layer book460 job460 allowance460 3 = true := by decide +kernel
private theorem e460_4 : Tight.layer book460 job460 allowance460 4 = true := by decide +kernel
private theorem e460_5 : Tight.layer book460 job460 allowance460 5 = true := by decide +kernel
private theorem e460_6 : Tight.layer book460 job460 allowance460 6 = true := by decide +kernel
private theorem e460_7 : Tight.layer book460 job460 allowance460 7 = true := by decide +kernel
private theorem e460_8 : Tight.layer book460 job460 allowance460 8 = true := by decide +kernel
private theorem e460_9 : Tight.layer book460 job460 allowance460 9 = true := by decide +kernel
private theorem e460_10 : Tight.layer book460 job460 allowance460 10 = true := by decide +kernel
private theorem e460_11 : Tight.layer book460 job460 allowance460 11 = true := by decide +kernel
private theorem e460_12 : Tight.layer book460 job460 allowance460 12 = true := by decide +kernel
private theorem e460_13 : Tight.layer book460 job460 allowance460 13 = true := by decide +kernel
private theorem e460_14 : Tight.layer book460 job460 allowance460 14 = true := by decide +kernel
private theorem e460_15 : Tight.layer book460 job460 allowance460 15 = true := by decide +kernel
private theorem e460_16 : Tight.layer book460 job460 allowance460 16 = true := by decide +kernel
private theorem e460_17 : Tight.layer book460 job460 allowance460 17 = true := by decide +kernel
private theorem e460_18 : Tight.layer book460 job460 allowance460 18 = true := by decide +kernel
private theorem e460_19 : Tight.layer book460 job460 allowance460 19 = true := by decide +kernel
private theorem e460_20 : Tight.layer book460 job460 allowance460 20 = true := by decide +kernel

theorem scan460 : Tight.Scan book460 job460 allowance460 :=
  ⟨e460_0,e460_1,e460_2,e460_3,e460_4,e460_5,e460_6,e460_7,e460_8,e460_9,e460_10,e460_11,e460_12,e460_13,e460_14,e460_15,e460_16,e460_17,e460_18,e460_19,e460_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan460
