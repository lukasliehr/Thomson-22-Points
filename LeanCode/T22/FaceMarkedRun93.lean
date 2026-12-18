import T22.FaceMarkedOdd
import T22.FaceMarkedData93

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs93 : book93.rates.valid witness93.q job93.mesh job93.rule := by decide +kernel
private theorem p93_0 : Two.layer book93 job93 false 0 = true := by decide +kernel
private theorem p93_1 : Two.layer book93 job93 false 1 = true := by decide +kernel
private theorem p93_2 : Two.layer book93 job93 false 2 = true := by decide +kernel
private theorem p93_3 : Two.layer book93 job93 false 3 = true := by decide +kernel
private theorem p93_4 : Two.layer book93 job93 false 4 = true := by decide +kernel
private theorem p93_5 : Two.layer book93 job93 false 5 = true := by decide +kernel
private theorem p93_6 : Two.layer book93 job93 false 6 = true := by decide +kernel
private theorem p93_7 : Two.layer book93 job93 false 7 = true := by decide +kernel
private theorem p93_8 : Two.layer book93 job93 false 8 = true := by decide +kernel
private theorem p93_9 : Two.layer book93 job93 false 9 = true := by decide +kernel
private theorem p93_10 : Two.layer book93 job93 false 10 = true := by decide +kernel
private theorem p93_11 : Two.layer book93 job93 false 11 = true := by decide +kernel
private theorem p93_12 : Two.layer book93 job93 false 12 = true := by decide +kernel
private theorem p93_13 : Two.layer book93 job93 false 13 = true := by decide +kernel
private theorem p93_14 : Two.layer book93 job93 false 14 = true := by decide +kernel
private theorem p93_15 : Two.layer book93 job93 false 15 = true := by decide +kernel
private theorem p93_16 : Two.layer book93 job93 false 16 = true := by decide +kernel
private theorem p93_17 : Two.layer book93 job93 false 17 = true := by decide +kernel
private theorem p93_18 : Two.layer book93 job93 false 18 = true := by decide +kernel
private theorem p93_19 : Two.layer book93 job93 false 19 = true := by decide +kernel
private theorem p93_20 : Two.layer book93 job93 false 20 = true := by decide +kernel

theorem scan93 : Two.Scan book93 job93 false :=
  ⟨p93_0,p93_1,p93_2,p93_3,p93_4,p93_5,p93_6,p93_7,p93_8,p93_9,p93_10,p93_11,p93_12,p93_13,p93_14,p93_15,p93_16,p93_17,p93_18,p93_19,p93_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan93
