import T22.FaceMarkedOdd
import T22.FaceMarkedData10

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs10 : book10.rates.valid witness10.q job10.mesh job10.rule := by decide +kernel
private theorem p10_0 : Two.layer book10 job10 false 0 = true := by decide +kernel
private theorem p10_1 : Two.layer book10 job10 false 1 = true := by decide +kernel
private theorem p10_2 : Two.layer book10 job10 false 2 = true := by decide +kernel
private theorem p10_3 : Two.layer book10 job10 false 3 = true := by decide +kernel
private theorem p10_4 : Two.layer book10 job10 false 4 = true := by decide +kernel
private theorem p10_5 : Two.layer book10 job10 false 5 = true := by decide +kernel
private theorem p10_6 : Two.layer book10 job10 false 6 = true := by decide +kernel
private theorem p10_7 : Two.layer book10 job10 false 7 = true := by decide +kernel
private theorem p10_8 : Two.layer book10 job10 false 8 = true := by decide +kernel
private theorem p10_9 : Two.layer book10 job10 false 9 = true := by decide +kernel
private theorem p10_10 : Two.layer book10 job10 false 10 = true := by decide +kernel
private theorem p10_11 : Two.layer book10 job10 false 11 = true := by decide +kernel
private theorem p10_12 : Two.layer book10 job10 false 12 = true := by decide +kernel
private theorem p10_13 : Two.layer book10 job10 false 13 = true := by decide +kernel
private theorem p10_14 : Two.layer book10 job10 false 14 = true := by decide +kernel
private theorem p10_15 : Two.layer book10 job10 false 15 = true := by decide +kernel
private theorem p10_16 : Two.layer book10 job10 false 16 = true := by decide +kernel
private theorem p10_17 : Two.layer book10 job10 false 17 = true := by decide +kernel
private theorem p10_18 : Two.layer book10 job10 false 18 = true := by decide +kernel
private theorem p10_19 : Two.layer book10 job10 false 19 = true := by decide +kernel
private theorem p10_20 : Two.layer book10 job10 false 20 = true := by decide +kernel

theorem scan10 : Two.Scan book10 job10 false :=
  ⟨p10_0,p10_1,p10_2,p10_3,p10_4,p10_5,p10_6,p10_7,p10_8,p10_9,p10_10,p10_11,p10_12,p10_13,p10_14,p10_15,p10_16,p10_17,p10_18,p10_19,p10_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan10
