import T22.FaceWideData347

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs347 : book347.rates.valid wideWitness347.q job347.mesh job347.rule := by decide +kernel
private theorem e347_0 : Tight.layer book347 job347 allowance347 0 = true := by decide +kernel
private theorem e347_1 : Tight.layer book347 job347 allowance347 1 = true := by decide +kernel
private theorem e347_2 : Tight.layer book347 job347 allowance347 2 = true := by decide +kernel
private theorem e347_3 : Tight.layer book347 job347 allowance347 3 = true := by decide +kernel
private theorem e347_4 : Tight.layer book347 job347 allowance347 4 = true := by decide +kernel
private theorem e347_5 : Tight.layer book347 job347 allowance347 5 = true := by decide +kernel
private theorem e347_6 : Tight.layer book347 job347 allowance347 6 = true := by decide +kernel
private theorem e347_7 : Tight.layer book347 job347 allowance347 7 = true := by decide +kernel
private theorem e347_8 : Tight.layer book347 job347 allowance347 8 = true := by decide +kernel
private theorem e347_9 : Tight.layer book347 job347 allowance347 9 = true := by decide +kernel
private theorem e347_10 : Tight.layer book347 job347 allowance347 10 = true := by decide +kernel
private theorem e347_11 : Tight.layer book347 job347 allowance347 11 = true := by decide +kernel
private theorem e347_12 : Tight.layer book347 job347 allowance347 12 = true := by decide +kernel
private theorem e347_13 : Tight.layer book347 job347 allowance347 13 = true := by decide +kernel
private theorem e347_14 : Tight.layer book347 job347 allowance347 14 = true := by decide +kernel
private theorem e347_15 : Tight.layer book347 job347 allowance347 15 = true := by decide +kernel
private theorem e347_16 : Tight.layer book347 job347 allowance347 16 = true := by decide +kernel
private theorem e347_17 : Tight.layer book347 job347 allowance347 17 = true := by decide +kernel
private theorem e347_18 : Tight.layer book347 job347 allowance347 18 = true := by decide +kernel
private theorem e347_19 : Tight.layer book347 job347 allowance347 19 = true := by decide +kernel
private theorem e347_20 : Tight.layer book347 job347 allowance347 20 = true := by decide +kernel

theorem scan347 : Tight.Scan book347 job347 allowance347 :=
  ⟨e347_0,e347_1,e347_2,e347_3,e347_4,e347_5,e347_6,e347_7,e347_8,e347_9,e347_10,e347_11,e347_12,e347_13,e347_14,e347_15,e347_16,e347_17,e347_18,e347_19,e347_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan347
