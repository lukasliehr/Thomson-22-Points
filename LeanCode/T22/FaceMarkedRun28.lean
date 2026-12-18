import T22.FaceMarkedOdd
import T22.FaceMarkedData28

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs28 : book28.rates.valid witness28.q job28.mesh job28.rule := by decide +kernel
private theorem p28_0 : Two.layer book28 job28 false 0 = true := by decide +kernel
private theorem p28_1 : Two.layer book28 job28 false 1 = true := by decide +kernel
private theorem p28_2 : Two.layer book28 job28 false 2 = true := by decide +kernel
private theorem p28_3 : Two.layer book28 job28 false 3 = true := by decide +kernel
private theorem p28_4 : Two.layer book28 job28 false 4 = true := by decide +kernel
private theorem p28_5 : Two.layer book28 job28 false 5 = true := by decide +kernel
private theorem p28_6 : Two.layer book28 job28 false 6 = true := by decide +kernel
private theorem p28_7 : Two.layer book28 job28 false 7 = true := by decide +kernel
private theorem p28_8 : Two.layer book28 job28 false 8 = true := by decide +kernel
private theorem p28_9 : Two.layer book28 job28 false 9 = true := by decide +kernel
private theorem p28_10 : Two.layer book28 job28 false 10 = true := by decide +kernel
private theorem p28_11 : Two.layer book28 job28 false 11 = true := by decide +kernel
private theorem p28_12 : Two.layer book28 job28 false 12 = true := by decide +kernel
private theorem p28_13 : Two.layer book28 job28 false 13 = true := by decide +kernel
private theorem p28_14 : Two.layer book28 job28 false 14 = true := by decide +kernel
private theorem p28_15 : Two.layer book28 job28 false 15 = true := by decide +kernel
private theorem p28_16 : Two.layer book28 job28 false 16 = true := by decide +kernel
private theorem p28_17 : Two.layer book28 job28 false 17 = true := by decide +kernel
private theorem p28_18 : Two.layer book28 job28 false 18 = true := by decide +kernel
private theorem p28_19 : Two.layer book28 job28 false 19 = true := by decide +kernel
private theorem p28_20 : Two.layer book28 job28 false 20 = true := by decide +kernel

theorem scan28 : Two.Scan book28 job28 false :=
  ⟨p28_0,p28_1,p28_2,p28_3,p28_4,p28_5,p28_6,p28_7,p28_8,p28_9,p28_10,p28_11,p28_12,p28_13,p28_14,p28_15,p28_16,p28_17,p28_18,p28_19,p28_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan28
