import T22.FaceWideData5994

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs5994 : book5994.rates.valid wideWitness5994.q job5994.mesh job5994.rule := by decide +kernel
private theorem e5994_0 : Tight.layer book5994 job5994 allowance5994 0 = true := by decide +kernel
private theorem e5994_1 : Tight.layer book5994 job5994 allowance5994 1 = true := by decide +kernel
private theorem e5994_2 : Tight.layer book5994 job5994 allowance5994 2 = true := by decide +kernel
private theorem e5994_3 : Tight.layer book5994 job5994 allowance5994 3 = true := by decide +kernel
private theorem e5994_4 : Tight.layer book5994 job5994 allowance5994 4 = true := by decide +kernel
private theorem e5994_5 : Tight.layer book5994 job5994 allowance5994 5 = true := by decide +kernel
private theorem e5994_6 : Tight.layer book5994 job5994 allowance5994 6 = true := by decide +kernel
private theorem e5994_7 : Tight.layer book5994 job5994 allowance5994 7 = true := by decide +kernel
private theorem e5994_8 : Tight.layer book5994 job5994 allowance5994 8 = true := by decide +kernel
private theorem e5994_9 : Tight.layer book5994 job5994 allowance5994 9 = true := by decide +kernel
private theorem e5994_10 : Tight.layer book5994 job5994 allowance5994 10 = true := by decide +kernel
private theorem e5994_11 : Tight.layer book5994 job5994 allowance5994 11 = true := by decide +kernel
private theorem e5994_12 : Tight.layer book5994 job5994 allowance5994 12 = true := by decide +kernel
private theorem e5994_13 : Tight.layer book5994 job5994 allowance5994 13 = true := by decide +kernel
private theorem e5994_14 : Tight.layer book5994 job5994 allowance5994 14 = true := by decide +kernel
private theorem e5994_15 : Tight.layer book5994 job5994 allowance5994 15 = true := by decide +kernel
private theorem e5994_16 : Tight.layer book5994 job5994 allowance5994 16 = true := by decide +kernel
private theorem e5994_17 : Tight.layer book5994 job5994 allowance5994 17 = true := by decide +kernel
private theorem e5994_18 : Tight.layer book5994 job5994 allowance5994 18 = true := by decide +kernel
private theorem e5994_19 : Tight.layer book5994 job5994 allowance5994 19 = true := by decide +kernel
private theorem e5994_20 : Tight.layer book5994 job5994 allowance5994 20 = true := by decide +kernel

theorem scan5994 : Tight.Scan book5994 job5994 allowance5994 :=
  ⟨e5994_0,e5994_1,e5994_2,e5994_3,e5994_4,e5994_5,e5994_6,e5994_7,e5994_8,e5994_9,e5994_10,e5994_11,e5994_12,e5994_13,e5994_14,e5994_15,e5994_16,e5994_17,e5994_18,e5994_19,e5994_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan5994
