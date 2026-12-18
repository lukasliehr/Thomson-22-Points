import T22.FaceMarkedOdd
import T22.FaceMarkedData42

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs42 : book42.rates.valid witness42.q job42.mesh job42.rule := by decide +kernel
private theorem p42_0 : Two.layer book42 job42 false 0 = true := by decide +kernel
private theorem p42_1 : Two.layer book42 job42 false 1 = true := by decide +kernel
private theorem p42_2 : Two.layer book42 job42 false 2 = true := by decide +kernel
private theorem p42_3 : Two.layer book42 job42 false 3 = true := by decide +kernel
private theorem p42_4 : Two.layer book42 job42 false 4 = true := by decide +kernel
private theorem p42_5 : Two.layer book42 job42 false 5 = true := by decide +kernel
private theorem p42_6 : Two.layer book42 job42 false 6 = true := by decide +kernel
private theorem p42_7 : Two.layer book42 job42 false 7 = true := by decide +kernel
private theorem p42_8 : Two.layer book42 job42 false 8 = true := by decide +kernel
private theorem p42_9 : Two.layer book42 job42 false 9 = true := by decide +kernel
private theorem p42_10 : Two.layer book42 job42 false 10 = true := by decide +kernel
private theorem p42_11 : Two.layer book42 job42 false 11 = true := by decide +kernel
private theorem p42_12 : Two.layer book42 job42 false 12 = true := by decide +kernel
private theorem p42_13 : Two.layer book42 job42 false 13 = true := by decide +kernel
private theorem p42_14 : Two.layer book42 job42 false 14 = true := by decide +kernel
private theorem p42_15 : Two.layer book42 job42 false 15 = true := by decide +kernel
private theorem p42_16 : Two.layer book42 job42 false 16 = true := by decide +kernel
private theorem p42_17 : Two.layer book42 job42 false 17 = true := by decide +kernel
private theorem p42_18 : Two.layer book42 job42 false 18 = true := by decide +kernel
private theorem p42_19 : Two.layer book42 job42 false 19 = true := by decide +kernel
private theorem p42_20 : Two.layer book42 job42 false 20 = true := by decide +kernel

theorem scan42 : Two.Scan book42 job42 false :=
  ⟨p42_0,p42_1,p42_2,p42_3,p42_4,p42_5,p42_6,p42_7,p42_8,p42_9,p42_10,p42_11,p42_12,p42_13,p42_14,p42_15,p42_16,p42_17,p42_18,p42_19,p42_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan42
