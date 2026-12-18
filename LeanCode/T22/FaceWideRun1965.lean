import T22.FaceWideData1965

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs1965 : book1965.rates.valid wideWitness1965.q job1965.mesh job1965.rule := by decide +kernel
private theorem e1965_0 : Tight.layer book1965 job1965 allowance1965 0 = true := by decide +kernel
private theorem e1965_1 : Tight.layer book1965 job1965 allowance1965 1 = true := by decide +kernel
private theorem e1965_2 : Tight.layer book1965 job1965 allowance1965 2 = true := by decide +kernel
private theorem e1965_3 : Tight.layer book1965 job1965 allowance1965 3 = true := by decide +kernel
private theorem e1965_4 : Tight.layer book1965 job1965 allowance1965 4 = true := by decide +kernel
private theorem e1965_5 : Tight.layer book1965 job1965 allowance1965 5 = true := by decide +kernel
private theorem e1965_6 : Tight.layer book1965 job1965 allowance1965 6 = true := by decide +kernel
private theorem e1965_7 : Tight.layer book1965 job1965 allowance1965 7 = true := by decide +kernel
private theorem e1965_8 : Tight.layer book1965 job1965 allowance1965 8 = true := by decide +kernel
private theorem e1965_9 : Tight.layer book1965 job1965 allowance1965 9 = true := by decide +kernel
private theorem e1965_10 : Tight.layer book1965 job1965 allowance1965 10 = true := by decide +kernel
private theorem e1965_11 : Tight.layer book1965 job1965 allowance1965 11 = true := by decide +kernel
private theorem e1965_12 : Tight.layer book1965 job1965 allowance1965 12 = true := by decide +kernel
private theorem e1965_13 : Tight.layer book1965 job1965 allowance1965 13 = true := by decide +kernel
private theorem e1965_14 : Tight.layer book1965 job1965 allowance1965 14 = true := by decide +kernel
private theorem e1965_15 : Tight.layer book1965 job1965 allowance1965 15 = true := by decide +kernel
private theorem e1965_16 : Tight.layer book1965 job1965 allowance1965 16 = true := by decide +kernel
private theorem e1965_17 : Tight.layer book1965 job1965 allowance1965 17 = true := by decide +kernel
private theorem e1965_18 : Tight.layer book1965 job1965 allowance1965 18 = true := by decide +kernel
private theorem e1965_19 : Tight.layer book1965 job1965 allowance1965 19 = true := by decide +kernel
private theorem e1965_20 : Tight.layer book1965 job1965 allowance1965 20 = true := by decide +kernel

theorem scan1965 : Tight.Scan book1965 job1965 allowance1965 :=
  ⟨e1965_0,e1965_1,e1965_2,e1965_3,e1965_4,e1965_5,e1965_6,e1965_7,e1965_8,e1965_9,e1965_10,e1965_11,e1965_12,e1965_13,e1965_14,e1965_15,e1965_16,e1965_17,e1965_18,e1965_19,e1965_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan1965
