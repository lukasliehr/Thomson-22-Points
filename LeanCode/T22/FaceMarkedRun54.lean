import T22.FaceMarkedOdd
import T22.FaceMarkedData54

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs54 : book54.rates.valid witness54.q job54.mesh job54.rule := by decide +kernel
private theorem p54_0 : Two.layer book54 job54 false 0 = true := by decide +kernel
private theorem p54_1 : Two.layer book54 job54 false 1 = true := by decide +kernel
private theorem p54_2 : Two.layer book54 job54 false 2 = true := by decide +kernel
private theorem p54_3 : Two.layer book54 job54 false 3 = true := by decide +kernel
private theorem p54_4 : Two.layer book54 job54 false 4 = true := by decide +kernel
private theorem p54_5 : Two.layer book54 job54 false 5 = true := by decide +kernel
private theorem p54_6 : Two.layer book54 job54 false 6 = true := by decide +kernel
private theorem p54_7 : Two.layer book54 job54 false 7 = true := by decide +kernel
private theorem p54_8 : Two.layer book54 job54 false 8 = true := by decide +kernel
private theorem p54_9 : Two.layer book54 job54 false 9 = true := by decide +kernel
private theorem p54_10 : Two.layer book54 job54 false 10 = true := by decide +kernel
private theorem p54_11 : Two.layer book54 job54 false 11 = true := by decide +kernel
private theorem p54_12 : Two.layer book54 job54 false 12 = true := by decide +kernel
private theorem p54_13 : Two.layer book54 job54 false 13 = true := by decide +kernel
private theorem p54_14 : Two.layer book54 job54 false 14 = true := by decide +kernel
private theorem p54_15 : Two.layer book54 job54 false 15 = true := by decide +kernel
private theorem p54_16 : Two.layer book54 job54 false 16 = true := by decide +kernel
private theorem p54_17 : Two.layer book54 job54 false 17 = true := by decide +kernel
private theorem p54_18 : Two.layer book54 job54 false 18 = true := by decide +kernel
private theorem p54_19 : Two.layer book54 job54 false 19 = true := by decide +kernel
private theorem p54_20 : Two.layer book54 job54 false 20 = true := by decide +kernel

theorem scan54 : Two.Scan book54 job54 false :=
  ⟨p54_0,p54_1,p54_2,p54_3,p54_4,p54_5,p54_6,p54_7,p54_8,p54_9,p54_10,p54_11,p54_12,p54_13,p54_14,p54_15,p54_16,p54_17,p54_18,p54_19,p54_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan54
