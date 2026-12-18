import T22.FaceWideData1966

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs1966 : book1966.rates.valid wideWitness1966.q job1966.mesh job1966.rule := by decide +kernel
private theorem e1966_0 : Tight.layer book1966 job1966 allowance1966 0 = true := by decide +kernel
private theorem e1966_1 : Tight.layer book1966 job1966 allowance1966 1 = true := by decide +kernel
private theorem e1966_2 : Tight.layer book1966 job1966 allowance1966 2 = true := by decide +kernel
private theorem e1966_3 : Tight.layer book1966 job1966 allowance1966 3 = true := by decide +kernel
private theorem e1966_4 : Tight.layer book1966 job1966 allowance1966 4 = true := by decide +kernel
private theorem e1966_5 : Tight.layer book1966 job1966 allowance1966 5 = true := by decide +kernel
private theorem e1966_6 : Tight.layer book1966 job1966 allowance1966 6 = true := by decide +kernel
private theorem e1966_7 : Tight.layer book1966 job1966 allowance1966 7 = true := by decide +kernel
private theorem e1966_8 : Tight.layer book1966 job1966 allowance1966 8 = true := by decide +kernel
private theorem e1966_9 : Tight.layer book1966 job1966 allowance1966 9 = true := by decide +kernel
private theorem e1966_10 : Tight.layer book1966 job1966 allowance1966 10 = true := by decide +kernel
private theorem e1966_11 : Tight.layer book1966 job1966 allowance1966 11 = true := by decide +kernel
private theorem e1966_12 : Tight.layer book1966 job1966 allowance1966 12 = true := by decide +kernel
private theorem e1966_13 : Tight.layer book1966 job1966 allowance1966 13 = true := by decide +kernel
private theorem e1966_14 : Tight.layer book1966 job1966 allowance1966 14 = true := by decide +kernel
private theorem e1966_15 : Tight.layer book1966 job1966 allowance1966 15 = true := by decide +kernel
private theorem e1966_16 : Tight.layer book1966 job1966 allowance1966 16 = true := by decide +kernel
private theorem e1966_17 : Tight.layer book1966 job1966 allowance1966 17 = true := by decide +kernel
private theorem e1966_18 : Tight.layer book1966 job1966 allowance1966 18 = true := by decide +kernel
private theorem e1966_19 : Tight.layer book1966 job1966 allowance1966 19 = true := by decide +kernel
private theorem e1966_20 : Tight.layer book1966 job1966 allowance1966 20 = true := by decide +kernel

theorem scan1966 : Tight.Scan book1966 job1966 allowance1966 :=
  ⟨e1966_0,e1966_1,e1966_2,e1966_3,e1966_4,e1966_5,e1966_6,e1966_7,e1966_8,e1966_9,e1966_10,e1966_11,e1966_12,e1966_13,e1966_14,e1966_15,e1966_16,e1966_17,e1966_18,e1966_19,e1966_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan1966
