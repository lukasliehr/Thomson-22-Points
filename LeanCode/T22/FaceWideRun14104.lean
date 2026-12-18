import T22.FaceWideData14104

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs14104 : book14104.rates.valid wideWitness14104.q job14104.mesh job14104.rule := by decide +kernel
private theorem e14104_0 : Tight.layer book14104 job14104 allowance14104 0 = true := by decide +kernel
private theorem e14104_1 : Tight.layer book14104 job14104 allowance14104 1 = true := by decide +kernel
private theorem e14104_2 : Tight.layer book14104 job14104 allowance14104 2 = true := by decide +kernel
private theorem e14104_3 : Tight.layer book14104 job14104 allowance14104 3 = true := by decide +kernel
private theorem e14104_4 : Tight.layer book14104 job14104 allowance14104 4 = true := by decide +kernel
private theorem e14104_5 : Tight.layer book14104 job14104 allowance14104 5 = true := by decide +kernel
private theorem e14104_6 : Tight.layer book14104 job14104 allowance14104 6 = true := by decide +kernel
private theorem e14104_7 : Tight.layer book14104 job14104 allowance14104 7 = true := by decide +kernel
private theorem e14104_8 : Tight.layer book14104 job14104 allowance14104 8 = true := by decide +kernel
private theorem e14104_9 : Tight.layer book14104 job14104 allowance14104 9 = true := by decide +kernel
private theorem e14104_10 : Tight.layer book14104 job14104 allowance14104 10 = true := by decide +kernel
private theorem e14104_11 : Tight.layer book14104 job14104 allowance14104 11 = true := by decide +kernel
private theorem e14104_12 : Tight.layer book14104 job14104 allowance14104 12 = true := by decide +kernel
private theorem e14104_13 : Tight.layer book14104 job14104 allowance14104 13 = true := by decide +kernel
private theorem e14104_14 : Tight.layer book14104 job14104 allowance14104 14 = true := by decide +kernel
private theorem e14104_15 : Tight.layer book14104 job14104 allowance14104 15 = true := by decide +kernel
private theorem e14104_16 : Tight.layer book14104 job14104 allowance14104 16 = true := by decide +kernel
private theorem e14104_17 : Tight.layer book14104 job14104 allowance14104 17 = true := by decide +kernel
private theorem e14104_18 : Tight.layer book14104 job14104 allowance14104 18 = true := by decide +kernel
private theorem e14104_19 : Tight.layer book14104 job14104 allowance14104 19 = true := by decide +kernel
private theorem e14104_20 : Tight.layer book14104 job14104 allowance14104 20 = true := by decide +kernel

theorem scan14104 : Tight.Scan book14104 job14104 allowance14104 :=
  ⟨e14104_0,e14104_1,e14104_2,e14104_3,e14104_4,e14104_5,e14104_6,e14104_7,e14104_8,e14104_9,e14104_10,e14104_11,e14104_12,e14104_13,e14104_14,e14104_15,e14104_16,e14104_17,e14104_18,e14104_19,e14104_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan14104
