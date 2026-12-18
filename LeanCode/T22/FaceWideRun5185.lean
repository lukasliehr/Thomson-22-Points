import T22.FaceWideData5185

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs5185 : book5185.rates.valid wideWitness5185.q job5185.mesh job5185.rule := by decide +kernel
private theorem e5185_0 : Tight.layer book5185 job5185 allowance5185 0 = true := by decide +kernel
private theorem e5185_1 : Tight.layer book5185 job5185 allowance5185 1 = true := by decide +kernel
private theorem e5185_2 : Tight.layer book5185 job5185 allowance5185 2 = true := by decide +kernel
private theorem e5185_3 : Tight.layer book5185 job5185 allowance5185 3 = true := by decide +kernel
private theorem e5185_4 : Tight.layer book5185 job5185 allowance5185 4 = true := by decide +kernel
private theorem e5185_5 : Tight.layer book5185 job5185 allowance5185 5 = true := by decide +kernel
private theorem e5185_6 : Tight.layer book5185 job5185 allowance5185 6 = true := by decide +kernel
private theorem e5185_7 : Tight.layer book5185 job5185 allowance5185 7 = true := by decide +kernel
private theorem e5185_8 : Tight.layer book5185 job5185 allowance5185 8 = true := by decide +kernel
private theorem e5185_9 : Tight.layer book5185 job5185 allowance5185 9 = true := by decide +kernel
private theorem e5185_10 : Tight.layer book5185 job5185 allowance5185 10 = true := by decide +kernel
private theorem e5185_11 : Tight.layer book5185 job5185 allowance5185 11 = true := by decide +kernel
private theorem e5185_12 : Tight.layer book5185 job5185 allowance5185 12 = true := by decide +kernel
private theorem e5185_13 : Tight.layer book5185 job5185 allowance5185 13 = true := by decide +kernel
private theorem e5185_14 : Tight.layer book5185 job5185 allowance5185 14 = true := by decide +kernel
private theorem e5185_15 : Tight.layer book5185 job5185 allowance5185 15 = true := by decide +kernel
private theorem e5185_16 : Tight.layer book5185 job5185 allowance5185 16 = true := by decide +kernel
private theorem e5185_17 : Tight.layer book5185 job5185 allowance5185 17 = true := by decide +kernel
private theorem e5185_18 : Tight.layer book5185 job5185 allowance5185 18 = true := by decide +kernel
private theorem e5185_19 : Tight.layer book5185 job5185 allowance5185 19 = true := by decide +kernel
private theorem e5185_20 : Tight.layer book5185 job5185 allowance5185 20 = true := by decide +kernel

theorem scan5185 : Tight.Scan book5185 job5185 allowance5185 :=
  ⟨e5185_0,e5185_1,e5185_2,e5185_3,e5185_4,e5185_5,e5185_6,e5185_7,e5185_8,e5185_9,e5185_10,e5185_11,e5185_12,e5185_13,e5185_14,e5185_15,e5185_16,e5185_17,e5185_18,e5185_19,e5185_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan5185
