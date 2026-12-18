import T22.FaceWideData9328

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs9328 : book9328.rates.valid wideWitness9328.q job9328.mesh job9328.rule := by decide +kernel
private theorem e9328_0 : Tight.layer book9328 job9328 allowance9328 0 = true := by decide +kernel
private theorem e9328_1 : Tight.layer book9328 job9328 allowance9328 1 = true := by decide +kernel
private theorem e9328_2 : Tight.layer book9328 job9328 allowance9328 2 = true := by decide +kernel
private theorem e9328_3 : Tight.layer book9328 job9328 allowance9328 3 = true := by decide +kernel
private theorem e9328_4 : Tight.layer book9328 job9328 allowance9328 4 = true := by decide +kernel
private theorem e9328_5 : Tight.layer book9328 job9328 allowance9328 5 = true := by decide +kernel
private theorem e9328_6 : Tight.layer book9328 job9328 allowance9328 6 = true := by decide +kernel
private theorem e9328_7 : Tight.layer book9328 job9328 allowance9328 7 = true := by decide +kernel
private theorem e9328_8 : Tight.layer book9328 job9328 allowance9328 8 = true := by decide +kernel
private theorem e9328_9 : Tight.layer book9328 job9328 allowance9328 9 = true := by decide +kernel
private theorem e9328_10 : Tight.layer book9328 job9328 allowance9328 10 = true := by decide +kernel
private theorem e9328_11 : Tight.layer book9328 job9328 allowance9328 11 = true := by decide +kernel
private theorem e9328_12 : Tight.layer book9328 job9328 allowance9328 12 = true := by decide +kernel
private theorem e9328_13 : Tight.layer book9328 job9328 allowance9328 13 = true := by decide +kernel
private theorem e9328_14 : Tight.layer book9328 job9328 allowance9328 14 = true := by decide +kernel
private theorem e9328_15 : Tight.layer book9328 job9328 allowance9328 15 = true := by decide +kernel
private theorem e9328_16 : Tight.layer book9328 job9328 allowance9328 16 = true := by decide +kernel
private theorem e9328_17 : Tight.layer book9328 job9328 allowance9328 17 = true := by decide +kernel
private theorem e9328_18 : Tight.layer book9328 job9328 allowance9328 18 = true := by decide +kernel
private theorem e9328_19 : Tight.layer book9328 job9328 allowance9328 19 = true := by decide +kernel
private theorem e9328_20 : Tight.layer book9328 job9328 allowance9328 20 = true := by decide +kernel

theorem scan9328 : Tight.Scan book9328 job9328 allowance9328 :=
  ⟨e9328_0,e9328_1,e9328_2,e9328_3,e9328_4,e9328_5,e9328_6,e9328_7,e9328_8,e9328_9,e9328_10,e9328_11,e9328_12,e9328_13,e9328_14,e9328_15,e9328_16,e9328_17,e9328_18,e9328_19,e9328_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan9328
