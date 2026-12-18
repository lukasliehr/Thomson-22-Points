import T22.FaceMarkedOdd
import T22.FaceMarkedData44

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs44 : book44.rates.valid witness44.q job44.mesh job44.rule := by decide +kernel
private theorem p44_0 : Two.layer book44 job44 false 0 = true := by decide +kernel
private theorem p44_1 : Two.layer book44 job44 false 1 = true := by decide +kernel
private theorem p44_2 : Two.layer book44 job44 false 2 = true := by decide +kernel
private theorem p44_3 : Two.layer book44 job44 false 3 = true := by decide +kernel
private theorem p44_4 : Two.layer book44 job44 false 4 = true := by decide +kernel
private theorem p44_5 : Two.layer book44 job44 false 5 = true := by decide +kernel
private theorem p44_6 : Two.layer book44 job44 false 6 = true := by decide +kernel
private theorem p44_7 : Two.layer book44 job44 false 7 = true := by decide +kernel
private theorem p44_8 : Two.layer book44 job44 false 8 = true := by decide +kernel
private theorem p44_9 : Two.layer book44 job44 false 9 = true := by decide +kernel
private theorem p44_10 : Two.layer book44 job44 false 10 = true := by decide +kernel
private theorem p44_11 : Two.layer book44 job44 false 11 = true := by decide +kernel
private theorem p44_12 : Two.layer book44 job44 false 12 = true := by decide +kernel
private theorem p44_13 : Two.layer book44 job44 false 13 = true := by decide +kernel
private theorem p44_14 : Two.layer book44 job44 false 14 = true := by decide +kernel
private theorem p44_15 : Two.layer book44 job44 false 15 = true := by decide +kernel
private theorem p44_16 : Two.layer book44 job44 false 16 = true := by decide +kernel
private theorem p44_17 : Two.layer book44 job44 false 17 = true := by decide +kernel
private theorem p44_18 : Two.layer book44 job44 false 18 = true := by decide +kernel
private theorem p44_19 : Two.layer book44 job44 false 19 = true := by decide +kernel
private theorem p44_20 : Two.layer book44 job44 false 20 = true := by decide +kernel

theorem scan44 : Two.Scan book44 job44 false :=
  ⟨p44_0,p44_1,p44_2,p44_3,p44_4,p44_5,p44_6,p44_7,p44_8,p44_9,p44_10,p44_11,p44_12,p44_13,p44_14,p44_15,p44_16,p44_17,p44_18,p44_19,p44_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan44
