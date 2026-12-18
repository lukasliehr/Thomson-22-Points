import T22.FaceWideData453

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs453 : book453.rates.valid wideWitness453.q job453.mesh job453.rule := by decide +kernel
private theorem e453_0 : Tight.layer book453 job453 allowance453 0 = true := by decide +kernel
private theorem e453_1 : Tight.layer book453 job453 allowance453 1 = true := by decide +kernel
private theorem e453_2 : Tight.layer book453 job453 allowance453 2 = true := by decide +kernel
private theorem e453_3 : Tight.layer book453 job453 allowance453 3 = true := by decide +kernel
private theorem e453_4 : Tight.layer book453 job453 allowance453 4 = true := by decide +kernel
private theorem e453_5 : Tight.layer book453 job453 allowance453 5 = true := by decide +kernel
private theorem e453_6 : Tight.layer book453 job453 allowance453 6 = true := by decide +kernel
private theorem e453_7 : Tight.layer book453 job453 allowance453 7 = true := by decide +kernel
private theorem e453_8 : Tight.layer book453 job453 allowance453 8 = true := by decide +kernel
private theorem e453_9 : Tight.layer book453 job453 allowance453 9 = true := by decide +kernel
private theorem e453_10 : Tight.layer book453 job453 allowance453 10 = true := by decide +kernel
private theorem e453_11 : Tight.layer book453 job453 allowance453 11 = true := by decide +kernel
private theorem e453_12 : Tight.layer book453 job453 allowance453 12 = true := by decide +kernel
private theorem e453_13 : Tight.layer book453 job453 allowance453 13 = true := by decide +kernel
private theorem e453_14 : Tight.layer book453 job453 allowance453 14 = true := by decide +kernel
private theorem e453_15 : Tight.layer book453 job453 allowance453 15 = true := by decide +kernel
private theorem e453_16 : Tight.layer book453 job453 allowance453 16 = true := by decide +kernel
private theorem e453_17 : Tight.layer book453 job453 allowance453 17 = true := by decide +kernel
private theorem e453_18 : Tight.layer book453 job453 allowance453 18 = true := by decide +kernel
private theorem e453_19 : Tight.layer book453 job453 allowance453 19 = true := by decide +kernel
private theorem e453_20 : Tight.layer book453 job453 allowance453 20 = true := by decide +kernel

theorem scan453 : Tight.Scan book453 job453 allowance453 :=
  ⟨e453_0,e453_1,e453_2,e453_3,e453_4,e453_5,e453_6,e453_7,e453_8,e453_9,e453_10,e453_11,e453_12,e453_13,e453_14,e453_15,e453_16,e453_17,e453_18,e453_19,e453_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan453
