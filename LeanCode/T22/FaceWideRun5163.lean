import T22.FaceWideData5163

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs5163 : book5163.rates.valid wideWitness5163.q job5163.mesh job5163.rule := by decide +kernel
private theorem e5163_0 : Tight.layer book5163 job5163 allowance5163 0 = true := by decide +kernel
private theorem e5163_1 : Tight.layer book5163 job5163 allowance5163 1 = true := by decide +kernel
private theorem e5163_2 : Tight.layer book5163 job5163 allowance5163 2 = true := by decide +kernel
private theorem e5163_3 : Tight.layer book5163 job5163 allowance5163 3 = true := by decide +kernel
private theorem e5163_4 : Tight.layer book5163 job5163 allowance5163 4 = true := by decide +kernel
private theorem e5163_5 : Tight.layer book5163 job5163 allowance5163 5 = true := by decide +kernel
private theorem e5163_6 : Tight.layer book5163 job5163 allowance5163 6 = true := by decide +kernel
private theorem e5163_7 : Tight.layer book5163 job5163 allowance5163 7 = true := by decide +kernel
private theorem e5163_8 : Tight.layer book5163 job5163 allowance5163 8 = true := by decide +kernel
private theorem e5163_9 : Tight.layer book5163 job5163 allowance5163 9 = true := by decide +kernel
private theorem e5163_10 : Tight.layer book5163 job5163 allowance5163 10 = true := by decide +kernel
private theorem e5163_11 : Tight.layer book5163 job5163 allowance5163 11 = true := by decide +kernel
private theorem e5163_12 : Tight.layer book5163 job5163 allowance5163 12 = true := by decide +kernel
private theorem e5163_13 : Tight.layer book5163 job5163 allowance5163 13 = true := by decide +kernel
private theorem e5163_14 : Tight.layer book5163 job5163 allowance5163 14 = true := by decide +kernel
private theorem e5163_15 : Tight.layer book5163 job5163 allowance5163 15 = true := by decide +kernel
private theorem e5163_16 : Tight.layer book5163 job5163 allowance5163 16 = true := by decide +kernel
private theorem e5163_17 : Tight.layer book5163 job5163 allowance5163 17 = true := by decide +kernel
private theorem e5163_18 : Tight.layer book5163 job5163 allowance5163 18 = true := by decide +kernel
private theorem e5163_19 : Tight.layer book5163 job5163 allowance5163 19 = true := by decide +kernel
private theorem e5163_20 : Tight.layer book5163 job5163 allowance5163 20 = true := by decide +kernel

theorem scan5163 : Tight.Scan book5163 job5163 allowance5163 :=
  ⟨e5163_0,e5163_1,e5163_2,e5163_3,e5163_4,e5163_5,e5163_6,e5163_7,e5163_8,e5163_9,e5163_10,e5163_11,e5163_12,e5163_13,e5163_14,e5163_15,e5163_16,e5163_17,e5163_18,e5163_19,e5163_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan5163
