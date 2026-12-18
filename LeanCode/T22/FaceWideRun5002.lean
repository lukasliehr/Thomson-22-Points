import T22.FaceWideData5002

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs5002 : book5002.rates.valid wideWitness5002.q job5002.mesh job5002.rule := by decide +kernel
private theorem e5002_0 : Tight.layer book5002 job5002 allowance5002 0 = true := by decide +kernel
private theorem e5002_1 : Tight.layer book5002 job5002 allowance5002 1 = true := by decide +kernel
private theorem e5002_2 : Tight.layer book5002 job5002 allowance5002 2 = true := by decide +kernel
private theorem e5002_3 : Tight.layer book5002 job5002 allowance5002 3 = true := by decide +kernel
private theorem e5002_4 : Tight.layer book5002 job5002 allowance5002 4 = true := by decide +kernel
private theorem e5002_5 : Tight.layer book5002 job5002 allowance5002 5 = true := by decide +kernel
private theorem e5002_6 : Tight.layer book5002 job5002 allowance5002 6 = true := by decide +kernel
private theorem e5002_7 : Tight.layer book5002 job5002 allowance5002 7 = true := by decide +kernel
private theorem e5002_8 : Tight.layer book5002 job5002 allowance5002 8 = true := by decide +kernel
private theorem e5002_9 : Tight.layer book5002 job5002 allowance5002 9 = true := by decide +kernel
private theorem e5002_10 : Tight.layer book5002 job5002 allowance5002 10 = true := by decide +kernel
private theorem e5002_11 : Tight.layer book5002 job5002 allowance5002 11 = true := by decide +kernel
private theorem e5002_12 : Tight.layer book5002 job5002 allowance5002 12 = true := by decide +kernel
private theorem e5002_13 : Tight.layer book5002 job5002 allowance5002 13 = true := by decide +kernel
private theorem e5002_14 : Tight.layer book5002 job5002 allowance5002 14 = true := by decide +kernel
private theorem e5002_15 : Tight.layer book5002 job5002 allowance5002 15 = true := by decide +kernel
private theorem e5002_16 : Tight.layer book5002 job5002 allowance5002 16 = true := by decide +kernel
private theorem e5002_17 : Tight.layer book5002 job5002 allowance5002 17 = true := by decide +kernel
private theorem e5002_18 : Tight.layer book5002 job5002 allowance5002 18 = true := by decide +kernel
private theorem e5002_19 : Tight.layer book5002 job5002 allowance5002 19 = true := by decide +kernel
private theorem e5002_20 : Tight.layer book5002 job5002 allowance5002 20 = true := by decide +kernel

theorem scan5002 : Tight.Scan book5002 job5002 allowance5002 :=
  ⟨e5002_0,e5002_1,e5002_2,e5002_3,e5002_4,e5002_5,e5002_6,e5002_7,e5002_8,e5002_9,e5002_10,e5002_11,e5002_12,e5002_13,e5002_14,e5002_15,e5002_16,e5002_17,e5002_18,e5002_19,e5002_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan5002
