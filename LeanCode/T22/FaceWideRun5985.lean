import T22.FaceWideData5985

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs5985 : book5985.rates.valid wideWitness5985.q job5985.mesh job5985.rule := by decide +kernel
private theorem e5985_0 : Tight.layer book5985 job5985 allowance5985 0 = true := by decide +kernel
private theorem e5985_1 : Tight.layer book5985 job5985 allowance5985 1 = true := by decide +kernel
private theorem e5985_2 : Tight.layer book5985 job5985 allowance5985 2 = true := by decide +kernel
private theorem e5985_3 : Tight.layer book5985 job5985 allowance5985 3 = true := by decide +kernel
private theorem e5985_4 : Tight.layer book5985 job5985 allowance5985 4 = true := by decide +kernel
private theorem e5985_5 : Tight.layer book5985 job5985 allowance5985 5 = true := by decide +kernel
private theorem e5985_6 : Tight.layer book5985 job5985 allowance5985 6 = true := by decide +kernel
private theorem e5985_7 : Tight.layer book5985 job5985 allowance5985 7 = true := by decide +kernel
private theorem e5985_8 : Tight.layer book5985 job5985 allowance5985 8 = true := by decide +kernel
private theorem e5985_9 : Tight.layer book5985 job5985 allowance5985 9 = true := by decide +kernel
private theorem e5985_10 : Tight.layer book5985 job5985 allowance5985 10 = true := by decide +kernel
private theorem e5985_11 : Tight.layer book5985 job5985 allowance5985 11 = true := by decide +kernel
private theorem e5985_12 : Tight.layer book5985 job5985 allowance5985 12 = true := by decide +kernel
private theorem e5985_13 : Tight.layer book5985 job5985 allowance5985 13 = true := by decide +kernel
private theorem e5985_14 : Tight.layer book5985 job5985 allowance5985 14 = true := by decide +kernel
private theorem e5985_15 : Tight.layer book5985 job5985 allowance5985 15 = true := by decide +kernel
private theorem e5985_16 : Tight.layer book5985 job5985 allowance5985 16 = true := by decide +kernel
private theorem e5985_17 : Tight.layer book5985 job5985 allowance5985 17 = true := by decide +kernel
private theorem e5985_18 : Tight.layer book5985 job5985 allowance5985 18 = true := by decide +kernel
private theorem e5985_19 : Tight.layer book5985 job5985 allowance5985 19 = true := by decide +kernel
private theorem e5985_20 : Tight.layer book5985 job5985 allowance5985 20 = true := by decide +kernel

theorem scan5985 : Tight.Scan book5985 job5985 allowance5985 :=
  ⟨e5985_0,e5985_1,e5985_2,e5985_3,e5985_4,e5985_5,e5985_6,e5985_7,e5985_8,e5985_9,e5985_10,e5985_11,e5985_12,e5985_13,e5985_14,e5985_15,e5985_16,e5985_17,e5985_18,e5985_19,e5985_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan5985
