import T22.FaceWideData260

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs260 : book260.rates.valid wideWitness260.q job260.mesh job260.rule := by decide +kernel
private theorem e260_0 : Tight.layer book260 job260 allowance260 0 = true := by decide +kernel
private theorem e260_1 : Tight.layer book260 job260 allowance260 1 = true := by decide +kernel
private theorem e260_2 : Tight.layer book260 job260 allowance260 2 = true := by decide +kernel
private theorem e260_3 : Tight.layer book260 job260 allowance260 3 = true := by decide +kernel
private theorem e260_4 : Tight.layer book260 job260 allowance260 4 = true := by decide +kernel
private theorem e260_5 : Tight.layer book260 job260 allowance260 5 = true := by decide +kernel
private theorem e260_6 : Tight.layer book260 job260 allowance260 6 = true := by decide +kernel
private theorem e260_7 : Tight.layer book260 job260 allowance260 7 = true := by decide +kernel
private theorem e260_8 : Tight.layer book260 job260 allowance260 8 = true := by decide +kernel
private theorem e260_9 : Tight.layer book260 job260 allowance260 9 = true := by decide +kernel
private theorem e260_10 : Tight.layer book260 job260 allowance260 10 = true := by decide +kernel
private theorem e260_11 : Tight.layer book260 job260 allowance260 11 = true := by decide +kernel
private theorem e260_12 : Tight.layer book260 job260 allowance260 12 = true := by decide +kernel
private theorem e260_13 : Tight.layer book260 job260 allowance260 13 = true := by decide +kernel
private theorem e260_14 : Tight.layer book260 job260 allowance260 14 = true := by decide +kernel
private theorem e260_15 : Tight.layer book260 job260 allowance260 15 = true := by decide +kernel
private theorem e260_16 : Tight.layer book260 job260 allowance260 16 = true := by decide +kernel
private theorem e260_17 : Tight.layer book260 job260 allowance260 17 = true := by decide +kernel
private theorem e260_18 : Tight.layer book260 job260 allowance260 18 = true := by decide +kernel
private theorem e260_19 : Tight.layer book260 job260 allowance260 19 = true := by decide +kernel
private theorem e260_20 : Tight.layer book260 job260 allowance260 20 = true := by decide +kernel

theorem scan260 : Tight.Scan book260 job260 allowance260 :=
  ⟨e260_0,e260_1,e260_2,e260_3,e260_4,e260_5,e260_6,e260_7,e260_8,e260_9,e260_10,e260_11,e260_12,e260_13,e260_14,e260_15,e260_16,e260_17,e260_18,e260_19,e260_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan260
