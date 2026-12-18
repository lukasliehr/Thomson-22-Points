import T22.FaceMarkedOdd
import T22.FaceMarkedData6

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs6 : book6.rates.valid witness6.q job6.mesh job6.rule := by decide +kernel
private theorem p6_0 : Two.layer book6 job6 false 0 = true := by decide +kernel
private theorem p6_1 : Two.layer book6 job6 false 1 = true := by decide +kernel
private theorem p6_2 : Two.layer book6 job6 false 2 = true := by decide +kernel
private theorem p6_3 : Two.layer book6 job6 false 3 = true := by decide +kernel
private theorem p6_4 : Two.layer book6 job6 false 4 = true := by decide +kernel
private theorem p6_5 : Two.layer book6 job6 false 5 = true := by decide +kernel
private theorem p6_6 : Two.layer book6 job6 false 6 = true := by decide +kernel
private theorem p6_7 : Two.layer book6 job6 false 7 = true := by decide +kernel
private theorem p6_8 : Two.layer book6 job6 false 8 = true := by decide +kernel
private theorem p6_9 : Two.layer book6 job6 false 9 = true := by decide +kernel
private theorem p6_10 : Two.layer book6 job6 false 10 = true := by decide +kernel
private theorem p6_11 : Two.layer book6 job6 false 11 = true := by decide +kernel
private theorem p6_12 : Two.layer book6 job6 false 12 = true := by decide +kernel
private theorem p6_13 : Two.layer book6 job6 false 13 = true := by decide +kernel
private theorem p6_14 : Two.layer book6 job6 false 14 = true := by decide +kernel
private theorem p6_15 : Two.layer book6 job6 false 15 = true := by decide +kernel
private theorem p6_16 : Two.layer book6 job6 false 16 = true := by decide +kernel
private theorem p6_17 : Two.layer book6 job6 false 17 = true := by decide +kernel
private theorem p6_18 : Two.layer book6 job6 false 18 = true := by decide +kernel
private theorem p6_19 : Two.layer book6 job6 false 19 = true := by decide +kernel
private theorem p6_20 : Two.layer book6 job6 false 20 = true := by decide +kernel

theorem scan6 : Two.Scan book6 job6 false :=
  ⟨p6_0,p6_1,p6_2,p6_3,p6_4,p6_5,p6_6,p6_7,p6_8,p6_9,p6_10,p6_11,p6_12,p6_13,p6_14,p6_15,p6_16,p6_17,p6_18,p6_19,p6_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan6
