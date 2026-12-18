import T22.FaceMarkedOdd
import T22.FaceMarkedData87

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs87 : book87.rates.valid witness87.q job87.mesh job87.rule := by decide +kernel
private theorem p87_0 : Two.layer book87 job87 false 0 = true := by decide +kernel
private theorem p87_1 : Two.layer book87 job87 false 1 = true := by decide +kernel
private theorem p87_2 : Two.layer book87 job87 false 2 = true := by decide +kernel
private theorem p87_3 : Two.layer book87 job87 false 3 = true := by decide +kernel
private theorem p87_4 : Two.layer book87 job87 false 4 = true := by decide +kernel
private theorem p87_5 : Two.layer book87 job87 false 5 = true := by decide +kernel
private theorem p87_6 : Two.layer book87 job87 false 6 = true := by decide +kernel
private theorem p87_7 : Two.layer book87 job87 false 7 = true := by decide +kernel
private theorem p87_8 : Two.layer book87 job87 false 8 = true := by decide +kernel
private theorem p87_9 : Two.layer book87 job87 false 9 = true := by decide +kernel
private theorem p87_10 : Two.layer book87 job87 false 10 = true := by decide +kernel
private theorem p87_11 : Two.layer book87 job87 false 11 = true := by decide +kernel
private theorem p87_12 : Two.layer book87 job87 false 12 = true := by decide +kernel
private theorem p87_13 : Two.layer book87 job87 false 13 = true := by decide +kernel
private theorem p87_14 : Two.layer book87 job87 false 14 = true := by decide +kernel
private theorem p87_15 : Two.layer book87 job87 false 15 = true := by decide +kernel
private theorem p87_16 : Two.layer book87 job87 false 16 = true := by decide +kernel
private theorem p87_17 : Two.layer book87 job87 false 17 = true := by decide +kernel
private theorem p87_18 : Two.layer book87 job87 false 18 = true := by decide +kernel
private theorem p87_19 : Two.layer book87 job87 false 19 = true := by decide +kernel
private theorem p87_20 : Two.layer book87 job87 false 20 = true := by decide +kernel

theorem scan87 : Two.Scan book87 job87 false :=
  ⟨p87_0,p87_1,p87_2,p87_3,p87_4,p87_5,p87_6,p87_7,p87_8,p87_9,p87_10,p87_11,p87_12,p87_13,p87_14,p87_15,p87_16,p87_17,p87_18,p87_19,p87_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan87
