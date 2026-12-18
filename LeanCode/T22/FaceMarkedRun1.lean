import T22.FaceMarkedSpeed
import T22.FaceMarkedData1

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs1 : book1.rates.valid witness1.q job1.mesh job1.rule := by decide +kernel
private theorem p1_0 : Swift.layer book1 job1 false 0 = true := by decide +kernel
private theorem p1_1 : Swift.layer book1 job1 false 1 = true := by decide +kernel
private theorem p1_2 : Swift.layer book1 job1 false 2 = true := by decide +kernel
private theorem p1_3 : Swift.layer book1 job1 false 3 = true := by decide +kernel
private theorem p1_4 : Swift.layer book1 job1 false 4 = true := by decide +kernel
private theorem p1_5 : Swift.layer book1 job1 false 5 = true := by decide +kernel
private theorem p1_6 : Swift.layer book1 job1 false 6 = true := by decide +kernel
private theorem p1_7 : Swift.layer book1 job1 false 7 = true := by decide +kernel
private theorem p1_8 : Swift.layer book1 job1 false 8 = true := by decide +kernel
private theorem p1_9 : Swift.layer book1 job1 false 9 = true := by decide +kernel
private theorem p1_10 : Swift.layer book1 job1 false 10 = true := by decide +kernel
private theorem p1_11 : Swift.layer book1 job1 false 11 = true := by decide +kernel
private theorem p1_12 : Swift.layer book1 job1 false 12 = true := by decide +kernel
private theorem p1_13 : Swift.layer book1 job1 false 13 = true := by decide +kernel
private theorem p1_14 : Swift.layer book1 job1 false 14 = true := by decide +kernel
private theorem p1_15 : Swift.layer book1 job1 false 15 = true := by decide +kernel
private theorem p1_16 : Swift.layer book1 job1 false 16 = true := by decide +kernel
private theorem p1_17 : Swift.layer book1 job1 false 17 = true := by decide +kernel
private theorem p1_18 : Swift.layer book1 job1 false 18 = true := by decide +kernel
private theorem p1_19 : Swift.layer book1 job1 false 19 = true := by decide +kernel
private theorem p1_20 : Swift.layer book1 job1 false 20 = true := by decide +kernel

theorem scan1 : Swift.Scan book1 job1 false :=
  ⟨p1_0,p1_1,p1_2,p1_3,p1_4,p1_5,p1_6,p1_7,p1_8,p1_9,p1_10,p1_11,p1_12,p1_13,p1_14,p1_15,p1_16,p1_17,p1_18,p1_19,p1_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan1
