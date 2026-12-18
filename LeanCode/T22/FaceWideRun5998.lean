import T22.FaceWideData5998

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs5998 : book5998.rates.valid wideWitness5998.q job5998.mesh job5998.rule := by decide +kernel
private theorem e5998_0 : Tight.layer book5998 job5998 allowance5998 0 = true := by decide +kernel
private theorem e5998_1 : Tight.layer book5998 job5998 allowance5998 1 = true := by decide +kernel
private theorem e5998_2 : Tight.layer book5998 job5998 allowance5998 2 = true := by decide +kernel
private theorem e5998_3 : Tight.layer book5998 job5998 allowance5998 3 = true := by decide +kernel
private theorem e5998_4 : Tight.layer book5998 job5998 allowance5998 4 = true := by decide +kernel
private theorem e5998_5 : Tight.layer book5998 job5998 allowance5998 5 = true := by decide +kernel
private theorem e5998_6 : Tight.layer book5998 job5998 allowance5998 6 = true := by decide +kernel
private theorem e5998_7 : Tight.layer book5998 job5998 allowance5998 7 = true := by decide +kernel
private theorem e5998_8 : Tight.layer book5998 job5998 allowance5998 8 = true := by decide +kernel
private theorem e5998_9 : Tight.layer book5998 job5998 allowance5998 9 = true := by decide +kernel
private theorem e5998_10 : Tight.layer book5998 job5998 allowance5998 10 = true := by decide +kernel
private theorem e5998_11 : Tight.layer book5998 job5998 allowance5998 11 = true := by decide +kernel
private theorem e5998_12 : Tight.layer book5998 job5998 allowance5998 12 = true := by decide +kernel
private theorem e5998_13 : Tight.layer book5998 job5998 allowance5998 13 = true := by decide +kernel
private theorem e5998_14 : Tight.layer book5998 job5998 allowance5998 14 = true := by decide +kernel
private theorem e5998_15 : Tight.layer book5998 job5998 allowance5998 15 = true := by decide +kernel
private theorem e5998_16 : Tight.layer book5998 job5998 allowance5998 16 = true := by decide +kernel
private theorem e5998_17 : Tight.layer book5998 job5998 allowance5998 17 = true := by decide +kernel
private theorem e5998_18 : Tight.layer book5998 job5998 allowance5998 18 = true := by decide +kernel
private theorem e5998_19 : Tight.layer book5998 job5998 allowance5998 19 = true := by decide +kernel
private theorem e5998_20 : Tight.layer book5998 job5998 allowance5998 20 = true := by decide +kernel

theorem scan5998 : Tight.Scan book5998 job5998 allowance5998 :=
  ⟨e5998_0,e5998_1,e5998_2,e5998_3,e5998_4,e5998_5,e5998_6,e5998_7,e5998_8,e5998_9,e5998_10,e5998_11,e5998_12,e5998_13,e5998_14,e5998_15,e5998_16,e5998_17,e5998_18,e5998_19,e5998_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan5998
