import T22.FaceMarkedOdd
import T22.FaceMarkedData9

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs9 : book9.rates.valid witness9.q job9.mesh job9.rule := by decide +kernel
private theorem p9_0 : Two.layer book9 job9 false 0 = true := by decide +kernel
private theorem p9_1 : Two.layer book9 job9 false 1 = true := by decide +kernel
private theorem p9_2 : Two.layer book9 job9 false 2 = true := by decide +kernel
private theorem p9_3 : Two.layer book9 job9 false 3 = true := by decide +kernel
private theorem p9_4 : Two.layer book9 job9 false 4 = true := by decide +kernel
private theorem p9_5 : Two.layer book9 job9 false 5 = true := by decide +kernel
private theorem p9_6 : Two.layer book9 job9 false 6 = true := by decide +kernel
private theorem p9_7 : Two.layer book9 job9 false 7 = true := by decide +kernel
private theorem p9_8 : Two.layer book9 job9 false 8 = true := by decide +kernel
private theorem p9_9 : Two.layer book9 job9 false 9 = true := by decide +kernel
private theorem p9_10 : Two.layer book9 job9 false 10 = true := by decide +kernel
private theorem p9_11 : Two.layer book9 job9 false 11 = true := by decide +kernel
private theorem p9_12 : Two.layer book9 job9 false 12 = true := by decide +kernel
private theorem p9_13 : Two.layer book9 job9 false 13 = true := by decide +kernel
private theorem p9_14 : Two.layer book9 job9 false 14 = true := by decide +kernel
private theorem p9_15 : Two.layer book9 job9 false 15 = true := by decide +kernel
private theorem p9_16 : Two.layer book9 job9 false 16 = true := by decide +kernel
private theorem p9_17 : Two.layer book9 job9 false 17 = true := by decide +kernel
private theorem p9_18 : Two.layer book9 job9 false 18 = true := by decide +kernel
private theorem p9_19 : Two.layer book9 job9 false 19 = true := by decide +kernel
private theorem p9_20 : Two.layer book9 job9 false 20 = true := by decide +kernel

theorem scan9 : Two.Scan book9 job9 false :=
  ⟨p9_0,p9_1,p9_2,p9_3,p9_4,p9_5,p9_6,p9_7,p9_8,p9_9,p9_10,p9_11,p9_12,p9_13,p9_14,p9_15,p9_16,p9_17,p9_18,p9_19,p9_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan9
