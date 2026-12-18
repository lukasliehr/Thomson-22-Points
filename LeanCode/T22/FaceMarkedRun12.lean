import T22.FaceMarkedOdd
import T22.FaceMarkedData12

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs12 : book12.rates.valid witness12.q job12.mesh job12.rule := by decide +kernel
private theorem p12_0 : Two.layer book12 job12 false 0 = true := by decide +kernel
private theorem p12_1 : Two.layer book12 job12 false 1 = true := by decide +kernel
private theorem p12_2 : Two.layer book12 job12 false 2 = true := by decide +kernel
private theorem p12_3 : Two.layer book12 job12 false 3 = true := by decide +kernel
private theorem p12_4 : Two.layer book12 job12 false 4 = true := by decide +kernel
private theorem p12_5 : Two.layer book12 job12 false 5 = true := by decide +kernel
private theorem p12_6 : Two.layer book12 job12 false 6 = true := by decide +kernel
private theorem p12_7 : Two.layer book12 job12 false 7 = true := by decide +kernel
private theorem p12_8 : Two.layer book12 job12 false 8 = true := by decide +kernel
private theorem p12_9 : Two.layer book12 job12 false 9 = true := by decide +kernel
private theorem p12_10 : Two.layer book12 job12 false 10 = true := by decide +kernel
private theorem p12_11 : Two.layer book12 job12 false 11 = true := by decide +kernel
private theorem p12_12 : Two.layer book12 job12 false 12 = true := by decide +kernel
private theorem p12_13 : Two.layer book12 job12 false 13 = true := by decide +kernel
private theorem p12_14 : Two.layer book12 job12 false 14 = true := by decide +kernel
private theorem p12_15 : Two.layer book12 job12 false 15 = true := by decide +kernel
private theorem p12_16 : Two.layer book12 job12 false 16 = true := by decide +kernel
private theorem p12_17 : Two.layer book12 job12 false 17 = true := by decide +kernel
private theorem p12_18 : Two.layer book12 job12 false 18 = true := by decide +kernel
private theorem p12_19 : Two.layer book12 job12 false 19 = true := by decide +kernel
private theorem p12_20 : Two.layer book12 job12 false 20 = true := by decide +kernel

theorem scan12 : Two.Scan book12 job12 false :=
  ⟨p12_0,p12_1,p12_2,p12_3,p12_4,p12_5,p12_6,p12_7,p12_8,p12_9,p12_10,p12_11,p12_12,p12_13,p12_14,p12_15,p12_16,p12_17,p12_18,p12_19,p12_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan12
