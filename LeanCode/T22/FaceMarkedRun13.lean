import T22.FaceMarkedOdd
import T22.FaceMarkedData13

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs13 : book13.rates.valid witness13.q job13.mesh job13.rule := by decide +kernel
private theorem p13_0 : Two.layer book13 job13 false 0 = true := by decide +kernel
private theorem p13_1 : Two.layer book13 job13 false 1 = true := by decide +kernel
private theorem p13_2 : Two.layer book13 job13 false 2 = true := by decide +kernel
private theorem p13_3 : Two.layer book13 job13 false 3 = true := by decide +kernel
private theorem p13_4 : Two.layer book13 job13 false 4 = true := by decide +kernel
private theorem p13_5 : Two.layer book13 job13 false 5 = true := by decide +kernel
private theorem p13_6 : Two.layer book13 job13 false 6 = true := by decide +kernel
private theorem p13_7 : Two.layer book13 job13 false 7 = true := by decide +kernel
private theorem p13_8 : Two.layer book13 job13 false 8 = true := by decide +kernel
private theorem p13_9 : Two.layer book13 job13 false 9 = true := by decide +kernel
private theorem p13_10 : Two.layer book13 job13 false 10 = true := by decide +kernel
private theorem p13_11 : Two.layer book13 job13 false 11 = true := by decide +kernel
private theorem p13_12 : Two.layer book13 job13 false 12 = true := by decide +kernel
private theorem p13_13 : Two.layer book13 job13 false 13 = true := by decide +kernel
private theorem p13_14 : Two.layer book13 job13 false 14 = true := by decide +kernel
private theorem p13_15 : Two.layer book13 job13 false 15 = true := by decide +kernel
private theorem p13_16 : Two.layer book13 job13 false 16 = true := by decide +kernel
private theorem p13_17 : Two.layer book13 job13 false 17 = true := by decide +kernel
private theorem p13_18 : Two.layer book13 job13 false 18 = true := by decide +kernel
private theorem p13_19 : Two.layer book13 job13 false 19 = true := by decide +kernel
private theorem p13_20 : Two.layer book13 job13 false 20 = true := by decide +kernel

theorem scan13 : Two.Scan book13 job13 false :=
  ⟨p13_0,p13_1,p13_2,p13_3,p13_4,p13_5,p13_6,p13_7,p13_8,p13_9,p13_10,p13_11,p13_12,p13_13,p13_14,p13_15,p13_16,p13_17,p13_18,p13_19,p13_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan13
