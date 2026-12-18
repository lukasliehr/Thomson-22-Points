import T22.FaceMarkedOdd
import T22.FaceMarkedData8

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs8 : book8.rates.valid witness8.q job8.mesh job8.rule := by decide +kernel
private theorem p8_0 : Two.layer book8 job8 false 0 = true := by decide +kernel
private theorem p8_1 : Two.layer book8 job8 false 1 = true := by decide +kernel
private theorem p8_2 : Two.layer book8 job8 false 2 = true := by decide +kernel
private theorem p8_3 : Two.layer book8 job8 false 3 = true := by decide +kernel
private theorem p8_4 : Two.layer book8 job8 false 4 = true := by decide +kernel
private theorem p8_5 : Two.layer book8 job8 false 5 = true := by decide +kernel
private theorem p8_6 : Two.layer book8 job8 false 6 = true := by decide +kernel
private theorem p8_7 : Two.layer book8 job8 false 7 = true := by decide +kernel
private theorem p8_8 : Two.layer book8 job8 false 8 = true := by decide +kernel
private theorem p8_9 : Two.layer book8 job8 false 9 = true := by decide +kernel
private theorem p8_10 : Two.layer book8 job8 false 10 = true := by decide +kernel
private theorem p8_11 : Two.layer book8 job8 false 11 = true := by decide +kernel
private theorem p8_12 : Two.layer book8 job8 false 12 = true := by decide +kernel
private theorem p8_13 : Two.layer book8 job8 false 13 = true := by decide +kernel
private theorem p8_14 : Two.layer book8 job8 false 14 = true := by decide +kernel
private theorem p8_15 : Two.layer book8 job8 false 15 = true := by decide +kernel
private theorem p8_16 : Two.layer book8 job8 false 16 = true := by decide +kernel
private theorem p8_17 : Two.layer book8 job8 false 17 = true := by decide +kernel
private theorem p8_18 : Two.layer book8 job8 false 18 = true := by decide +kernel
private theorem p8_19 : Two.layer book8 job8 false 19 = true := by decide +kernel
private theorem p8_20 : Two.layer book8 job8 false 20 = true := by decide +kernel

theorem scan8 : Two.Scan book8 job8 false :=
  ⟨p8_0,p8_1,p8_2,p8_3,p8_4,p8_5,p8_6,p8_7,p8_8,p8_9,p8_10,p8_11,p8_12,p8_13,p8_14,p8_15,p8_16,p8_17,p8_18,p8_19,p8_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan8
