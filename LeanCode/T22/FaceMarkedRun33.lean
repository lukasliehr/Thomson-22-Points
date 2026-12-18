import T22.FaceMarkedOdd
import T22.FaceMarkedData33

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs33 : book33.rates.valid witness33.q job33.mesh job33.rule := by decide +kernel
private theorem p33_0 : Two.layer book33 job33 false 0 = true := by decide +kernel
private theorem p33_1 : Two.layer book33 job33 false 1 = true := by decide +kernel
private theorem p33_2 : Two.layer book33 job33 false 2 = true := by decide +kernel
private theorem p33_3 : Two.layer book33 job33 false 3 = true := by decide +kernel
private theorem p33_4 : Two.layer book33 job33 false 4 = true := by decide +kernel
private theorem p33_5 : Two.layer book33 job33 false 5 = true := by decide +kernel
private theorem p33_6 : Two.layer book33 job33 false 6 = true := by decide +kernel
private theorem p33_7 : Two.layer book33 job33 false 7 = true := by decide +kernel
private theorem p33_8 : Two.layer book33 job33 false 8 = true := by decide +kernel
private theorem p33_9 : Two.layer book33 job33 false 9 = true := by decide +kernel
private theorem p33_10 : Two.layer book33 job33 false 10 = true := by decide +kernel
private theorem p33_11 : Two.layer book33 job33 false 11 = true := by decide +kernel
private theorem p33_12 : Two.layer book33 job33 false 12 = true := by decide +kernel
private theorem p33_13 : Two.layer book33 job33 false 13 = true := by decide +kernel
private theorem p33_14 : Two.layer book33 job33 false 14 = true := by decide +kernel
private theorem p33_15 : Two.layer book33 job33 false 15 = true := by decide +kernel
private theorem p33_16 : Two.layer book33 job33 false 16 = true := by decide +kernel
private theorem p33_17 : Two.layer book33 job33 false 17 = true := by decide +kernel
private theorem p33_18 : Two.layer book33 job33 false 18 = true := by decide +kernel
private theorem p33_19 : Two.layer book33 job33 false 19 = true := by decide +kernel
private theorem p33_20 : Two.layer book33 job33 false 20 = true := by decide +kernel

theorem scan33 : Two.Scan book33 job33 false :=
  ⟨p33_0,p33_1,p33_2,p33_3,p33_4,p33_5,p33_6,p33_7,p33_8,p33_9,p33_10,p33_11,p33_12,p33_13,p33_14,p33_15,p33_16,p33_17,p33_18,p33_19,p33_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan33
