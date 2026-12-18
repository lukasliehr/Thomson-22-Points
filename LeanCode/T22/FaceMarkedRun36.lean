import T22.FaceMarkedOdd
import T22.FaceMarkedData36

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs36 : book36.rates.valid witness36.q job36.mesh job36.rule := by decide +kernel
private theorem p36_0 : Two.layer book36 job36 false 0 = true := by decide +kernel
private theorem p36_1 : Two.layer book36 job36 false 1 = true := by decide +kernel
private theorem p36_2 : Two.layer book36 job36 false 2 = true := by decide +kernel
private theorem p36_3 : Two.layer book36 job36 false 3 = true := by decide +kernel
private theorem p36_4 : Two.layer book36 job36 false 4 = true := by decide +kernel
private theorem p36_5 : Two.layer book36 job36 false 5 = true := by decide +kernel
private theorem p36_6 : Two.layer book36 job36 false 6 = true := by decide +kernel
private theorem p36_7 : Two.layer book36 job36 false 7 = true := by decide +kernel
private theorem p36_8 : Two.layer book36 job36 false 8 = true := by decide +kernel
private theorem p36_9 : Two.layer book36 job36 false 9 = true := by decide +kernel
private theorem p36_10 : Two.layer book36 job36 false 10 = true := by decide +kernel
private theorem p36_11 : Two.layer book36 job36 false 11 = true := by decide +kernel
private theorem p36_12 : Two.layer book36 job36 false 12 = true := by decide +kernel
private theorem p36_13 : Two.layer book36 job36 false 13 = true := by decide +kernel
private theorem p36_14 : Two.layer book36 job36 false 14 = true := by decide +kernel
private theorem p36_15 : Two.layer book36 job36 false 15 = true := by decide +kernel
private theorem p36_16 : Two.layer book36 job36 false 16 = true := by decide +kernel
private theorem p36_17 : Two.layer book36 job36 false 17 = true := by decide +kernel
private theorem p36_18 : Two.layer book36 job36 false 18 = true := by decide +kernel
private theorem p36_19 : Two.layer book36 job36 false 19 = true := by decide +kernel
private theorem p36_20 : Two.layer book36 job36 false 20 = true := by decide +kernel

theorem scan36 : Two.Scan book36 job36 false :=
  ⟨p36_0,p36_1,p36_2,p36_3,p36_4,p36_5,p36_6,p36_7,p36_8,p36_9,p36_10,p36_11,p36_12,p36_13,p36_14,p36_15,p36_16,p36_17,p36_18,p36_19,p36_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan36
