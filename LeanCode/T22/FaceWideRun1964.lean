import T22.FaceWideData1964

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs1964 : book1964.rates.valid wideWitness1964.q job1964.mesh job1964.rule := by decide +kernel
private theorem e1964_0 : Tight.layer book1964 job1964 allowance1964 0 = true := by decide +kernel
private theorem e1964_1 : Tight.layer book1964 job1964 allowance1964 1 = true := by decide +kernel
private theorem e1964_2 : Tight.layer book1964 job1964 allowance1964 2 = true := by decide +kernel
private theorem e1964_3 : Tight.layer book1964 job1964 allowance1964 3 = true := by decide +kernel
private theorem e1964_4 : Tight.layer book1964 job1964 allowance1964 4 = true := by decide +kernel
private theorem e1964_5 : Tight.layer book1964 job1964 allowance1964 5 = true := by decide +kernel
private theorem e1964_6 : Tight.layer book1964 job1964 allowance1964 6 = true := by decide +kernel
private theorem e1964_7 : Tight.layer book1964 job1964 allowance1964 7 = true := by decide +kernel
private theorem e1964_8 : Tight.layer book1964 job1964 allowance1964 8 = true := by decide +kernel
private theorem e1964_9 : Tight.layer book1964 job1964 allowance1964 9 = true := by decide +kernel
private theorem e1964_10 : Tight.layer book1964 job1964 allowance1964 10 = true := by decide +kernel
private theorem e1964_11 : Tight.layer book1964 job1964 allowance1964 11 = true := by decide +kernel
private theorem e1964_12 : Tight.layer book1964 job1964 allowance1964 12 = true := by decide +kernel
private theorem e1964_13 : Tight.layer book1964 job1964 allowance1964 13 = true := by decide +kernel
private theorem e1964_14 : Tight.layer book1964 job1964 allowance1964 14 = true := by decide +kernel
private theorem e1964_15 : Tight.layer book1964 job1964 allowance1964 15 = true := by decide +kernel
private theorem e1964_16 : Tight.layer book1964 job1964 allowance1964 16 = true := by decide +kernel
private theorem e1964_17 : Tight.layer book1964 job1964 allowance1964 17 = true := by decide +kernel
private theorem e1964_18 : Tight.layer book1964 job1964 allowance1964 18 = true := by decide +kernel
private theorem e1964_19 : Tight.layer book1964 job1964 allowance1964 19 = true := by decide +kernel
private theorem e1964_20 : Tight.layer book1964 job1964 allowance1964 20 = true := by decide +kernel

theorem scan1964 : Tight.Scan book1964 job1964 allowance1964 :=
  ⟨e1964_0,e1964_1,e1964_2,e1964_3,e1964_4,e1964_5,e1964_6,e1964_7,e1964_8,e1964_9,e1964_10,e1964_11,e1964_12,e1964_13,e1964_14,e1964_15,e1964_16,e1964_17,e1964_18,e1964_19,e1964_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan1964
