import T22.FaceMarkedOdd
import T22.FaceMarkedData37

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs37 : book37.rates.valid witness37.q job37.mesh job37.rule := by decide +kernel
private theorem p37_0 : Two.layer book37 job37 false 0 = true := by decide +kernel
private theorem p37_1 : Two.layer book37 job37 false 1 = true := by decide +kernel
private theorem p37_2 : Two.layer book37 job37 false 2 = true := by decide +kernel
private theorem p37_3 : Two.layer book37 job37 false 3 = true := by decide +kernel
private theorem p37_4 : Two.layer book37 job37 false 4 = true := by decide +kernel
private theorem p37_5 : Two.layer book37 job37 false 5 = true := by decide +kernel
private theorem p37_6 : Two.layer book37 job37 false 6 = true := by decide +kernel
private theorem p37_7 : Two.layer book37 job37 false 7 = true := by decide +kernel
private theorem p37_8 : Two.layer book37 job37 false 8 = true := by decide +kernel
private theorem p37_9 : Two.layer book37 job37 false 9 = true := by decide +kernel
private theorem p37_10 : Two.layer book37 job37 false 10 = true := by decide +kernel
private theorem p37_11 : Two.layer book37 job37 false 11 = true := by decide +kernel
private theorem p37_12 : Two.layer book37 job37 false 12 = true := by decide +kernel
private theorem p37_13 : Two.layer book37 job37 false 13 = true := by decide +kernel
private theorem p37_14 : Two.layer book37 job37 false 14 = true := by decide +kernel
private theorem p37_15 : Two.layer book37 job37 false 15 = true := by decide +kernel
private theorem p37_16 : Two.layer book37 job37 false 16 = true := by decide +kernel
private theorem p37_17 : Two.layer book37 job37 false 17 = true := by decide +kernel
private theorem p37_18 : Two.layer book37 job37 false 18 = true := by decide +kernel
private theorem p37_19 : Two.layer book37 job37 false 19 = true := by decide +kernel
private theorem p37_20 : Two.layer book37 job37 false 20 = true := by decide +kernel

theorem scan37 : Two.Scan book37 job37 false :=
  ⟨p37_0,p37_1,p37_2,p37_3,p37_4,p37_5,p37_6,p37_7,p37_8,p37_9,p37_10,p37_11,p37_12,p37_13,p37_14,p37_15,p37_16,p37_17,p37_18,p37_19,p37_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan37
