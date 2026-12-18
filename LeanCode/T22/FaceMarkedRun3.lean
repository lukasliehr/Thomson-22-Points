import T22.FaceMarkedSpeed
import T22.FaceMarkedData3

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs3 : book3.rates.valid witness3.q job3.mesh job3.rule := by decide +kernel
private theorem p3_0 : Swift.layer book3 job3 false 0 = true := by decide +kernel
private theorem p3_1 : Swift.layer book3 job3 false 1 = true := by decide +kernel
private theorem p3_2 : Swift.layer book3 job3 false 2 = true := by decide +kernel
private theorem p3_3 : Swift.layer book3 job3 false 3 = true := by decide +kernel
private theorem p3_4 : Swift.layer book3 job3 false 4 = true := by decide +kernel
private theorem p3_5 : Swift.layer book3 job3 false 5 = true := by decide +kernel
private theorem p3_6 : Swift.layer book3 job3 false 6 = true := by decide +kernel
private theorem p3_7 : Swift.layer book3 job3 false 7 = true := by decide +kernel
private theorem p3_8 : Swift.layer book3 job3 false 8 = true := by decide +kernel
private theorem p3_9 : Swift.layer book3 job3 false 9 = true := by decide +kernel
private theorem p3_10 : Swift.layer book3 job3 false 10 = true := by decide +kernel
private theorem p3_11 : Swift.layer book3 job3 false 11 = true := by decide +kernel
private theorem p3_12 : Swift.layer book3 job3 false 12 = true := by decide +kernel
private theorem p3_13 : Swift.layer book3 job3 false 13 = true := by decide +kernel
private theorem p3_14 : Swift.layer book3 job3 false 14 = true := by decide +kernel
private theorem p3_15 : Swift.layer book3 job3 false 15 = true := by decide +kernel
private theorem p3_16 : Swift.layer book3 job3 false 16 = true := by decide +kernel
private theorem p3_17 : Swift.layer book3 job3 false 17 = true := by decide +kernel
private theorem p3_18 : Swift.layer book3 job3 false 18 = true := by decide +kernel
private theorem p3_19 : Swift.layer book3 job3 false 19 = true := by decide +kernel
private theorem p3_20 : Swift.layer book3 job3 false 20 = true := by decide +kernel

theorem scan3 : Swift.Scan book3 job3 false :=
  ⟨p3_0,p3_1,p3_2,p3_3,p3_4,p3_5,p3_6,p3_7,p3_8,p3_9,p3_10,p3_11,p3_12,p3_13,p3_14,p3_15,p3_16,p3_17,p3_18,p3_19,p3_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan3
