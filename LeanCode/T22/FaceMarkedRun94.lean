import T22.FaceMarkedOdd
import T22.FaceMarkedData94

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs94 : book94.rates.valid witness94.q job94.mesh job94.rule := by decide +kernel
private theorem p94_0 : Two.layer book94 job94 false 0 = true := by decide +kernel
private theorem p94_1 : Two.layer book94 job94 false 1 = true := by decide +kernel
private theorem p94_2 : Two.layer book94 job94 false 2 = true := by decide +kernel
private theorem p94_3 : Two.layer book94 job94 false 3 = true := by decide +kernel
private theorem p94_4 : Two.layer book94 job94 false 4 = true := by decide +kernel
private theorem p94_5 : Two.layer book94 job94 false 5 = true := by decide +kernel
private theorem p94_6 : Two.layer book94 job94 false 6 = true := by decide +kernel
private theorem p94_7 : Two.layer book94 job94 false 7 = true := by decide +kernel
private theorem p94_8 : Two.layer book94 job94 false 8 = true := by decide +kernel
private theorem p94_9 : Two.layer book94 job94 false 9 = true := by decide +kernel
private theorem p94_10 : Two.layer book94 job94 false 10 = true := by decide +kernel
private theorem p94_11 : Two.layer book94 job94 false 11 = true := by decide +kernel
private theorem p94_12 : Two.layer book94 job94 false 12 = true := by decide +kernel
private theorem p94_13 : Two.layer book94 job94 false 13 = true := by decide +kernel
private theorem p94_14 : Two.layer book94 job94 false 14 = true := by decide +kernel
private theorem p94_15 : Two.layer book94 job94 false 15 = true := by decide +kernel
private theorem p94_16 : Two.layer book94 job94 false 16 = true := by decide +kernel
private theorem p94_17 : Two.layer book94 job94 false 17 = true := by decide +kernel
private theorem p94_18 : Two.layer book94 job94 false 18 = true := by decide +kernel
private theorem p94_19 : Two.layer book94 job94 false 19 = true := by decide +kernel
private theorem p94_20 : Two.layer book94 job94 false 20 = true := by decide +kernel

theorem scan94 : Two.Scan book94 job94 false :=
  ⟨p94_0,p94_1,p94_2,p94_3,p94_4,p94_5,p94_6,p94_7,p94_8,p94_9,p94_10,p94_11,p94_12,p94_13,p94_14,p94_15,p94_16,p94_17,p94_18,p94_19,p94_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan94
