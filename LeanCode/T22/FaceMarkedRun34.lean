import T22.FaceMarkedOdd
import T22.FaceMarkedData34

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs34 : book34.rates.valid witness34.q job34.mesh job34.rule := by decide +kernel
private theorem p34_0 : Two.layer book34 job34 false 0 = true := by decide +kernel
private theorem p34_1 : Two.layer book34 job34 false 1 = true := by decide +kernel
private theorem p34_2 : Two.layer book34 job34 false 2 = true := by decide +kernel
private theorem p34_3 : Two.layer book34 job34 false 3 = true := by decide +kernel
private theorem p34_4 : Two.layer book34 job34 false 4 = true := by decide +kernel
private theorem p34_5 : Two.layer book34 job34 false 5 = true := by decide +kernel
private theorem p34_6 : Two.layer book34 job34 false 6 = true := by decide +kernel
private theorem p34_7 : Two.layer book34 job34 false 7 = true := by decide +kernel
private theorem p34_8 : Two.layer book34 job34 false 8 = true := by decide +kernel
private theorem p34_9 : Two.layer book34 job34 false 9 = true := by decide +kernel
private theorem p34_10 : Two.layer book34 job34 false 10 = true := by decide +kernel
private theorem p34_11 : Two.layer book34 job34 false 11 = true := by decide +kernel
private theorem p34_12 : Two.layer book34 job34 false 12 = true := by decide +kernel
private theorem p34_13 : Two.layer book34 job34 false 13 = true := by decide +kernel
private theorem p34_14 : Two.layer book34 job34 false 14 = true := by decide +kernel
private theorem p34_15 : Two.layer book34 job34 false 15 = true := by decide +kernel
private theorem p34_16 : Two.layer book34 job34 false 16 = true := by decide +kernel
private theorem p34_17 : Two.layer book34 job34 false 17 = true := by decide +kernel
private theorem p34_18 : Two.layer book34 job34 false 18 = true := by decide +kernel
private theorem p34_19 : Two.layer book34 job34 false 19 = true := by decide +kernel
private theorem p34_20 : Two.layer book34 job34 false 20 = true := by decide +kernel

theorem scan34 : Two.Scan book34 job34 false :=
  ⟨p34_0,p34_1,p34_2,p34_3,p34_4,p34_5,p34_6,p34_7,p34_8,p34_9,p34_10,p34_11,p34_12,p34_13,p34_14,p34_15,p34_16,p34_17,p34_18,p34_19,p34_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan34
