import T22.FaceMarkedOdd
import T22.FaceMarkedData92

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs92 : book92.rates.valid witness92.q job92.mesh job92.rule := by decide +kernel
private theorem p92_0 : Two.layer book92 job92 false 0 = true := by decide +kernel
private theorem p92_1 : Two.layer book92 job92 false 1 = true := by decide +kernel
private theorem p92_2 : Two.layer book92 job92 false 2 = true := by decide +kernel
private theorem p92_3 : Two.layer book92 job92 false 3 = true := by decide +kernel
private theorem p92_4 : Two.layer book92 job92 false 4 = true := by decide +kernel
private theorem p92_5 : Two.layer book92 job92 false 5 = true := by decide +kernel
private theorem p92_6 : Two.layer book92 job92 false 6 = true := by decide +kernel
private theorem p92_7 : Two.layer book92 job92 false 7 = true := by decide +kernel
private theorem p92_8 : Two.layer book92 job92 false 8 = true := by decide +kernel
private theorem p92_9 : Two.layer book92 job92 false 9 = true := by decide +kernel
private theorem p92_10 : Two.layer book92 job92 false 10 = true := by decide +kernel
private theorem p92_11 : Two.layer book92 job92 false 11 = true := by decide +kernel
private theorem p92_12 : Two.layer book92 job92 false 12 = true := by decide +kernel
private theorem p92_13 : Two.layer book92 job92 false 13 = true := by decide +kernel
private theorem p92_14 : Two.layer book92 job92 false 14 = true := by decide +kernel
private theorem p92_15 : Two.layer book92 job92 false 15 = true := by decide +kernel
private theorem p92_16 : Two.layer book92 job92 false 16 = true := by decide +kernel
private theorem p92_17 : Two.layer book92 job92 false 17 = true := by decide +kernel
private theorem p92_18 : Two.layer book92 job92 false 18 = true := by decide +kernel
private theorem p92_19 : Two.layer book92 job92 false 19 = true := by decide +kernel
private theorem p92_20 : Two.layer book92 job92 false 20 = true := by decide +kernel

theorem scan92 : Two.Scan book92 job92 false :=
  ⟨p92_0,p92_1,p92_2,p92_3,p92_4,p92_5,p92_6,p92_7,p92_8,p92_9,p92_10,p92_11,p92_12,p92_13,p92_14,p92_15,p92_16,p92_17,p92_18,p92_19,p92_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan92
