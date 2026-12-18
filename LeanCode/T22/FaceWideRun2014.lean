import T22.FaceWideData2014

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs2014 : book2014.rates.valid wideWitness2014.q job2014.mesh job2014.rule := by decide +kernel
private theorem e2014_0 : Tight.layer book2014 job2014 allowance2014 0 = true := by decide +kernel
private theorem e2014_1 : Tight.layer book2014 job2014 allowance2014 1 = true := by decide +kernel
private theorem e2014_2 : Tight.layer book2014 job2014 allowance2014 2 = true := by decide +kernel
private theorem e2014_3 : Tight.layer book2014 job2014 allowance2014 3 = true := by decide +kernel
private theorem e2014_4 : Tight.layer book2014 job2014 allowance2014 4 = true := by decide +kernel
private theorem e2014_5 : Tight.layer book2014 job2014 allowance2014 5 = true := by decide +kernel
private theorem e2014_6 : Tight.layer book2014 job2014 allowance2014 6 = true := by decide +kernel
private theorem e2014_7 : Tight.layer book2014 job2014 allowance2014 7 = true := by decide +kernel
private theorem e2014_8 : Tight.layer book2014 job2014 allowance2014 8 = true := by decide +kernel
private theorem e2014_9 : Tight.layer book2014 job2014 allowance2014 9 = true := by decide +kernel
private theorem e2014_10 : Tight.layer book2014 job2014 allowance2014 10 = true := by decide +kernel
private theorem e2014_11 : Tight.layer book2014 job2014 allowance2014 11 = true := by decide +kernel
private theorem e2014_12 : Tight.layer book2014 job2014 allowance2014 12 = true := by decide +kernel
private theorem e2014_13 : Tight.layer book2014 job2014 allowance2014 13 = true := by decide +kernel
private theorem e2014_14 : Tight.layer book2014 job2014 allowance2014 14 = true := by decide +kernel
private theorem e2014_15 : Tight.layer book2014 job2014 allowance2014 15 = true := by decide +kernel
private theorem e2014_16 : Tight.layer book2014 job2014 allowance2014 16 = true := by decide +kernel
private theorem e2014_17 : Tight.layer book2014 job2014 allowance2014 17 = true := by decide +kernel
private theorem e2014_18 : Tight.layer book2014 job2014 allowance2014 18 = true := by decide +kernel
private theorem e2014_19 : Tight.layer book2014 job2014 allowance2014 19 = true := by decide +kernel
private theorem e2014_20 : Tight.layer book2014 job2014 allowance2014 20 = true := by decide +kernel

theorem scan2014 : Tight.Scan book2014 job2014 allowance2014 :=
  ⟨e2014_0,e2014_1,e2014_2,e2014_3,e2014_4,e2014_5,e2014_6,e2014_7,e2014_8,e2014_9,e2014_10,e2014_11,e2014_12,e2014_13,e2014_14,e2014_15,e2014_16,e2014_17,e2014_18,e2014_19,e2014_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan2014
