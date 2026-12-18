import T22.FaceWideData939

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs939 : book939.rates.valid wideWitness939.q job939.mesh job939.rule := by decide +kernel
private theorem e939_0 : Tight.layer book939 job939 allowance939 0 = true := by decide +kernel
private theorem e939_1 : Tight.layer book939 job939 allowance939 1 = true := by decide +kernel
private theorem e939_2 : Tight.layer book939 job939 allowance939 2 = true := by decide +kernel
private theorem e939_3 : Tight.layer book939 job939 allowance939 3 = true := by decide +kernel
private theorem e939_4 : Tight.layer book939 job939 allowance939 4 = true := by decide +kernel
private theorem e939_5 : Tight.layer book939 job939 allowance939 5 = true := by decide +kernel
private theorem e939_6 : Tight.layer book939 job939 allowance939 6 = true := by decide +kernel
private theorem e939_7 : Tight.layer book939 job939 allowance939 7 = true := by decide +kernel
private theorem e939_8 : Tight.layer book939 job939 allowance939 8 = true := by decide +kernel
private theorem e939_9 : Tight.layer book939 job939 allowance939 9 = true := by decide +kernel
private theorem e939_10 : Tight.layer book939 job939 allowance939 10 = true := by decide +kernel
private theorem e939_11 : Tight.layer book939 job939 allowance939 11 = true := by decide +kernel
private theorem e939_12 : Tight.layer book939 job939 allowance939 12 = true := by decide +kernel
private theorem e939_13 : Tight.layer book939 job939 allowance939 13 = true := by decide +kernel
private theorem e939_14 : Tight.layer book939 job939 allowance939 14 = true := by decide +kernel
private theorem e939_15 : Tight.layer book939 job939 allowance939 15 = true := by decide +kernel
private theorem e939_16 : Tight.layer book939 job939 allowance939 16 = true := by decide +kernel
private theorem e939_17 : Tight.layer book939 job939 allowance939 17 = true := by decide +kernel
private theorem e939_18 : Tight.layer book939 job939 allowance939 18 = true := by decide +kernel
private theorem e939_19 : Tight.layer book939 job939 allowance939 19 = true := by decide +kernel
private theorem e939_20 : Tight.layer book939 job939 allowance939 20 = true := by decide +kernel

theorem scan939 : Tight.Scan book939 job939 allowance939 :=
  ⟨e939_0,e939_1,e939_2,e939_3,e939_4,e939_5,e939_6,e939_7,e939_8,e939_9,e939_10,e939_11,e939_12,e939_13,e939_14,e939_15,e939_16,e939_17,e939_18,e939_19,e939_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan939
