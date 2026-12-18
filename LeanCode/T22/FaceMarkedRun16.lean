import T22.FaceMarkedOdd
import T22.FaceMarkedData16

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs16 : book16.rates.valid witness16.q job16.mesh job16.rule := by decide +kernel
private theorem p16_0 : Two.layer book16 job16 false 0 = true := by decide +kernel
private theorem p16_1 : Two.layer book16 job16 false 1 = true := by decide +kernel
private theorem p16_2 : Two.layer book16 job16 false 2 = true := by decide +kernel
private theorem p16_3 : Two.layer book16 job16 false 3 = true := by decide +kernel
private theorem p16_4 : Two.layer book16 job16 false 4 = true := by decide +kernel
private theorem p16_5 : Two.layer book16 job16 false 5 = true := by decide +kernel
private theorem p16_6 : Two.layer book16 job16 false 6 = true := by decide +kernel
private theorem p16_7 : Two.layer book16 job16 false 7 = true := by decide +kernel
private theorem p16_8 : Two.layer book16 job16 false 8 = true := by decide +kernel
private theorem p16_9 : Two.layer book16 job16 false 9 = true := by decide +kernel
private theorem p16_10 : Two.layer book16 job16 false 10 = true := by decide +kernel
private theorem p16_11 : Two.layer book16 job16 false 11 = true := by decide +kernel
private theorem p16_12 : Two.layer book16 job16 false 12 = true := by decide +kernel
private theorem p16_13 : Two.layer book16 job16 false 13 = true := by decide +kernel
private theorem p16_14 : Two.layer book16 job16 false 14 = true := by decide +kernel
private theorem p16_15 : Two.layer book16 job16 false 15 = true := by decide +kernel
private theorem p16_16 : Two.layer book16 job16 false 16 = true := by decide +kernel
private theorem p16_17 : Two.layer book16 job16 false 17 = true := by decide +kernel
private theorem p16_18 : Two.layer book16 job16 false 18 = true := by decide +kernel
private theorem p16_19 : Two.layer book16 job16 false 19 = true := by decide +kernel
private theorem p16_20 : Two.layer book16 job16 false 20 = true := by decide +kernel

theorem scan16 : Two.Scan book16 job16 false :=
  ⟨p16_0,p16_1,p16_2,p16_3,p16_4,p16_5,p16_6,p16_7,p16_8,p16_9,p16_10,p16_11,p16_12,p16_13,p16_14,p16_15,p16_16,p16_17,p16_18,p16_19,p16_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan16
