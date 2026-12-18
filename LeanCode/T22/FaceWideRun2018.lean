import T22.FaceWideData2018

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs2018 : book2018.rates.valid wideWitness2018.q job2018.mesh job2018.rule := by decide +kernel
private theorem e2018_0 : Tight.layer book2018 job2018 allowance2018 0 = true := by decide +kernel
private theorem e2018_1 : Tight.layer book2018 job2018 allowance2018 1 = true := by decide +kernel
private theorem e2018_2 : Tight.layer book2018 job2018 allowance2018 2 = true := by decide +kernel
private theorem e2018_3 : Tight.layer book2018 job2018 allowance2018 3 = true := by decide +kernel
private theorem e2018_4 : Tight.layer book2018 job2018 allowance2018 4 = true := by decide +kernel
private theorem e2018_5 : Tight.layer book2018 job2018 allowance2018 5 = true := by decide +kernel
private theorem e2018_6 : Tight.layer book2018 job2018 allowance2018 6 = true := by decide +kernel
private theorem e2018_7 : Tight.layer book2018 job2018 allowance2018 7 = true := by decide +kernel
private theorem e2018_8 : Tight.layer book2018 job2018 allowance2018 8 = true := by decide +kernel
private theorem e2018_9 : Tight.layer book2018 job2018 allowance2018 9 = true := by decide +kernel
private theorem e2018_10 : Tight.layer book2018 job2018 allowance2018 10 = true := by decide +kernel
private theorem e2018_11 : Tight.layer book2018 job2018 allowance2018 11 = true := by decide +kernel
private theorem e2018_12 : Tight.layer book2018 job2018 allowance2018 12 = true := by decide +kernel
private theorem e2018_13 : Tight.layer book2018 job2018 allowance2018 13 = true := by decide +kernel
private theorem e2018_14 : Tight.layer book2018 job2018 allowance2018 14 = true := by decide +kernel
private theorem e2018_15 : Tight.layer book2018 job2018 allowance2018 15 = true := by decide +kernel
private theorem e2018_16 : Tight.layer book2018 job2018 allowance2018 16 = true := by decide +kernel
private theorem e2018_17 : Tight.layer book2018 job2018 allowance2018 17 = true := by decide +kernel
private theorem e2018_18 : Tight.layer book2018 job2018 allowance2018 18 = true := by decide +kernel
private theorem e2018_19 : Tight.layer book2018 job2018 allowance2018 19 = true := by decide +kernel
private theorem e2018_20 : Tight.layer book2018 job2018 allowance2018 20 = true := by decide +kernel

theorem scan2018 : Tight.Scan book2018 job2018 allowance2018 :=
  ⟨e2018_0,e2018_1,e2018_2,e2018_3,e2018_4,e2018_5,e2018_6,e2018_7,e2018_8,e2018_9,e2018_10,e2018_11,e2018_12,e2018_13,e2018_14,e2018_15,e2018_16,e2018_17,e2018_18,e2018_19,e2018_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan2018
