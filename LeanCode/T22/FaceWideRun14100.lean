import T22.FaceWideData14100

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs14100 : book14100.rates.valid wideWitness14100.q job14100.mesh job14100.rule := by decide +kernel
private theorem e14100_0 : Tight.layer book14100 job14100 allowance14100 0 = true := by decide +kernel
private theorem e14100_1 : Tight.layer book14100 job14100 allowance14100 1 = true := by decide +kernel
private theorem e14100_2 : Tight.layer book14100 job14100 allowance14100 2 = true := by decide +kernel
private theorem e14100_3 : Tight.layer book14100 job14100 allowance14100 3 = true := by decide +kernel
private theorem e14100_4 : Tight.layer book14100 job14100 allowance14100 4 = true := by decide +kernel
private theorem e14100_5 : Tight.layer book14100 job14100 allowance14100 5 = true := by decide +kernel
private theorem e14100_6 : Tight.layer book14100 job14100 allowance14100 6 = true := by decide +kernel
private theorem e14100_7 : Tight.layer book14100 job14100 allowance14100 7 = true := by decide +kernel
private theorem e14100_8 : Tight.layer book14100 job14100 allowance14100 8 = true := by decide +kernel
private theorem e14100_9 : Tight.layer book14100 job14100 allowance14100 9 = true := by decide +kernel
private theorem e14100_10 : Tight.layer book14100 job14100 allowance14100 10 = true := by decide +kernel
private theorem e14100_11 : Tight.layer book14100 job14100 allowance14100 11 = true := by decide +kernel
private theorem e14100_12 : Tight.layer book14100 job14100 allowance14100 12 = true := by decide +kernel
private theorem e14100_13 : Tight.layer book14100 job14100 allowance14100 13 = true := by decide +kernel
private theorem e14100_14 : Tight.layer book14100 job14100 allowance14100 14 = true := by decide +kernel
private theorem e14100_15 : Tight.layer book14100 job14100 allowance14100 15 = true := by decide +kernel
private theorem e14100_16 : Tight.layer book14100 job14100 allowance14100 16 = true := by decide +kernel
private theorem e14100_17 : Tight.layer book14100 job14100 allowance14100 17 = true := by decide +kernel
private theorem e14100_18 : Tight.layer book14100 job14100 allowance14100 18 = true := by decide +kernel
private theorem e14100_19 : Tight.layer book14100 job14100 allowance14100 19 = true := by decide +kernel
private theorem e14100_20 : Tight.layer book14100 job14100 allowance14100 20 = true := by decide +kernel

theorem scan14100 : Tight.Scan book14100 job14100 allowance14100 :=
  ⟨e14100_0,e14100_1,e14100_2,e14100_3,e14100_4,e14100_5,e14100_6,e14100_7,e14100_8,e14100_9,e14100_10,e14100_11,e14100_12,e14100_13,e14100_14,e14100_15,e14100_16,e14100_17,e14100_18,e14100_19,e14100_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan14100
