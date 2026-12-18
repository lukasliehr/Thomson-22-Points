import T22.FaceWideData1963

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs1963 : book1963.rates.valid wideWitness1963.q job1963.mesh job1963.rule := by decide +kernel
private theorem e1963_0 : Tight.layer book1963 job1963 allowance1963 0 = true := by decide +kernel
private theorem e1963_1 : Tight.layer book1963 job1963 allowance1963 1 = true := by decide +kernel
private theorem e1963_2 : Tight.layer book1963 job1963 allowance1963 2 = true := by decide +kernel
private theorem e1963_3 : Tight.layer book1963 job1963 allowance1963 3 = true := by decide +kernel
private theorem e1963_4 : Tight.layer book1963 job1963 allowance1963 4 = true := by decide +kernel
private theorem e1963_5 : Tight.layer book1963 job1963 allowance1963 5 = true := by decide +kernel
private theorem e1963_6 : Tight.layer book1963 job1963 allowance1963 6 = true := by decide +kernel
private theorem e1963_7 : Tight.layer book1963 job1963 allowance1963 7 = true := by decide +kernel
private theorem e1963_8 : Tight.layer book1963 job1963 allowance1963 8 = true := by decide +kernel
private theorem e1963_9 : Tight.layer book1963 job1963 allowance1963 9 = true := by decide +kernel
private theorem e1963_10 : Tight.layer book1963 job1963 allowance1963 10 = true := by decide +kernel
private theorem e1963_11 : Tight.layer book1963 job1963 allowance1963 11 = true := by decide +kernel
private theorem e1963_12 : Tight.layer book1963 job1963 allowance1963 12 = true := by decide +kernel
private theorem e1963_13 : Tight.layer book1963 job1963 allowance1963 13 = true := by decide +kernel
private theorem e1963_14 : Tight.layer book1963 job1963 allowance1963 14 = true := by decide +kernel
private theorem e1963_15 : Tight.layer book1963 job1963 allowance1963 15 = true := by decide +kernel
private theorem e1963_16 : Tight.layer book1963 job1963 allowance1963 16 = true := by decide +kernel
private theorem e1963_17 : Tight.layer book1963 job1963 allowance1963 17 = true := by decide +kernel
private theorem e1963_18 : Tight.layer book1963 job1963 allowance1963 18 = true := by decide +kernel
private theorem e1963_19 : Tight.layer book1963 job1963 allowance1963 19 = true := by decide +kernel
private theorem e1963_20 : Tight.layer book1963 job1963 allowance1963 20 = true := by decide +kernel

theorem scan1963 : Tight.Scan book1963 job1963 allowance1963 :=
  ⟨e1963_0,e1963_1,e1963_2,e1963_3,e1963_4,e1963_5,e1963_6,e1963_7,e1963_8,e1963_9,e1963_10,e1963_11,e1963_12,e1963_13,e1963_14,e1963_15,e1963_16,e1963_17,e1963_18,e1963_19,e1963_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan1963
