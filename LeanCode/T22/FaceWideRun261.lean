import T22.FaceWideData261

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs261 : book261.rates.valid wideWitness261.q job261.mesh job261.rule := by decide +kernel
private theorem e261_0 : Tight.layer book261 job261 allowance261 0 = true := by decide +kernel
private theorem e261_1 : Tight.layer book261 job261 allowance261 1 = true := by decide +kernel
private theorem e261_2 : Tight.layer book261 job261 allowance261 2 = true := by decide +kernel
private theorem e261_3 : Tight.layer book261 job261 allowance261 3 = true := by decide +kernel
private theorem e261_4 : Tight.layer book261 job261 allowance261 4 = true := by decide +kernel
private theorem e261_5 : Tight.layer book261 job261 allowance261 5 = true := by decide +kernel
private theorem e261_6 : Tight.layer book261 job261 allowance261 6 = true := by decide +kernel
private theorem e261_7 : Tight.layer book261 job261 allowance261 7 = true := by decide +kernel
private theorem e261_8 : Tight.layer book261 job261 allowance261 8 = true := by decide +kernel
private theorem e261_9 : Tight.layer book261 job261 allowance261 9 = true := by decide +kernel
private theorem e261_10 : Tight.layer book261 job261 allowance261 10 = true := by decide +kernel
private theorem e261_11 : Tight.layer book261 job261 allowance261 11 = true := by decide +kernel
private theorem e261_12 : Tight.layer book261 job261 allowance261 12 = true := by decide +kernel
private theorem e261_13 : Tight.layer book261 job261 allowance261 13 = true := by decide +kernel
private theorem e261_14 : Tight.layer book261 job261 allowance261 14 = true := by decide +kernel
private theorem e261_15 : Tight.layer book261 job261 allowance261 15 = true := by decide +kernel
private theorem e261_16 : Tight.layer book261 job261 allowance261 16 = true := by decide +kernel
private theorem e261_17 : Tight.layer book261 job261 allowance261 17 = true := by decide +kernel
private theorem e261_18 : Tight.layer book261 job261 allowance261 18 = true := by decide +kernel
private theorem e261_19 : Tight.layer book261 job261 allowance261 19 = true := by decide +kernel
private theorem e261_20 : Tight.layer book261 job261 allowance261 20 = true := by decide +kernel

theorem scan261 : Tight.Scan book261 job261 allowance261 :=
  ⟨e261_0,e261_1,e261_2,e261_3,e261_4,e261_5,e261_6,e261_7,e261_8,e261_9,e261_10,e261_11,e261_12,e261_13,e261_14,e261_15,e261_16,e261_17,e261_18,e261_19,e261_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan261
