import T22.FaceWideData5192

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs5192 : book5192.rates.valid wideWitness5192.q job5192.mesh job5192.rule := by decide +kernel
private theorem e5192_0 : Tight.layer book5192 job5192 allowance5192 0 = true := by decide +kernel
private theorem e5192_1 : Tight.layer book5192 job5192 allowance5192 1 = true := by decide +kernel
private theorem e5192_2 : Tight.layer book5192 job5192 allowance5192 2 = true := by decide +kernel
private theorem e5192_3 : Tight.layer book5192 job5192 allowance5192 3 = true := by decide +kernel
private theorem e5192_4 : Tight.layer book5192 job5192 allowance5192 4 = true := by decide +kernel
private theorem e5192_5 : Tight.layer book5192 job5192 allowance5192 5 = true := by decide +kernel
private theorem e5192_6 : Tight.layer book5192 job5192 allowance5192 6 = true := by decide +kernel
private theorem e5192_7 : Tight.layer book5192 job5192 allowance5192 7 = true := by decide +kernel
private theorem e5192_8 : Tight.layer book5192 job5192 allowance5192 8 = true := by decide +kernel
private theorem e5192_9 : Tight.layer book5192 job5192 allowance5192 9 = true := by decide +kernel
private theorem e5192_10 : Tight.layer book5192 job5192 allowance5192 10 = true := by decide +kernel
private theorem e5192_11 : Tight.layer book5192 job5192 allowance5192 11 = true := by decide +kernel
private theorem e5192_12 : Tight.layer book5192 job5192 allowance5192 12 = true := by decide +kernel
private theorem e5192_13 : Tight.layer book5192 job5192 allowance5192 13 = true := by decide +kernel
private theorem e5192_14 : Tight.layer book5192 job5192 allowance5192 14 = true := by decide +kernel
private theorem e5192_15 : Tight.layer book5192 job5192 allowance5192 15 = true := by decide +kernel
private theorem e5192_16 : Tight.layer book5192 job5192 allowance5192 16 = true := by decide +kernel
private theorem e5192_17 : Tight.layer book5192 job5192 allowance5192 17 = true := by decide +kernel
private theorem e5192_18 : Tight.layer book5192 job5192 allowance5192 18 = true := by decide +kernel
private theorem e5192_19 : Tight.layer book5192 job5192 allowance5192 19 = true := by decide +kernel
private theorem e5192_20 : Tight.layer book5192 job5192 allowance5192 20 = true := by decide +kernel

theorem scan5192 : Tight.Scan book5192 job5192 allowance5192 :=
  ⟨e5192_0,e5192_1,e5192_2,e5192_3,e5192_4,e5192_5,e5192_6,e5192_7,e5192_8,e5192_9,e5192_10,e5192_11,e5192_12,e5192_13,e5192_14,e5192_15,e5192_16,e5192_17,e5192_18,e5192_19,e5192_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan5192
