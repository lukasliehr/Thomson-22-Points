import T22.FaceMarkedOdd
import T22.FaceMarkedData14

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs14 : book14.rates.valid witness14.q job14.mesh job14.rule := by decide +kernel
private theorem p14_0 : Two.layer book14 job14 false 0 = true := by decide +kernel
private theorem p14_1 : Two.layer book14 job14 false 1 = true := by decide +kernel
private theorem p14_2 : Two.layer book14 job14 false 2 = true := by decide +kernel
private theorem p14_3 : Two.layer book14 job14 false 3 = true := by decide +kernel
private theorem p14_4 : Two.layer book14 job14 false 4 = true := by decide +kernel
private theorem p14_5 : Two.layer book14 job14 false 5 = true := by decide +kernel
private theorem p14_6 : Two.layer book14 job14 false 6 = true := by decide +kernel
private theorem p14_7 : Two.layer book14 job14 false 7 = true := by decide +kernel
private theorem p14_8 : Two.layer book14 job14 false 8 = true := by decide +kernel
private theorem p14_9 : Two.layer book14 job14 false 9 = true := by decide +kernel
private theorem p14_10 : Two.layer book14 job14 false 10 = true := by decide +kernel
private theorem p14_11 : Two.layer book14 job14 false 11 = true := by decide +kernel
private theorem p14_12 : Two.layer book14 job14 false 12 = true := by decide +kernel
private theorem p14_13 : Two.layer book14 job14 false 13 = true := by decide +kernel
private theorem p14_14 : Two.layer book14 job14 false 14 = true := by decide +kernel
private theorem p14_15 : Two.layer book14 job14 false 15 = true := by decide +kernel
private theorem p14_16 : Two.layer book14 job14 false 16 = true := by decide +kernel
private theorem p14_17 : Two.layer book14 job14 false 17 = true := by decide +kernel
private theorem p14_18 : Two.layer book14 job14 false 18 = true := by decide +kernel
private theorem p14_19 : Two.layer book14 job14 false 19 = true := by decide +kernel
private theorem p14_20 : Two.layer book14 job14 false 20 = true := by decide +kernel

theorem scan14 : Two.Scan book14 job14 false :=
  ⟨p14_0,p14_1,p14_2,p14_3,p14_4,p14_5,p14_6,p14_7,p14_8,p14_9,p14_10,p14_11,p14_12,p14_13,p14_14,p14_15,p14_16,p14_17,p14_18,p14_19,p14_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan14
