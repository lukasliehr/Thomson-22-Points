import T22.FaceMarkedOdd
import T22.FaceMarkedData82

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs82 : book82.rates.valid witness82.q job82.mesh job82.rule := by decide +kernel
private theorem p82_0 : Two.layer book82 job82 false 0 = true := by decide +kernel
private theorem p82_1 : Two.layer book82 job82 false 1 = true := by decide +kernel
private theorem p82_2 : Two.layer book82 job82 false 2 = true := by decide +kernel
private theorem p82_3 : Two.layer book82 job82 false 3 = true := by decide +kernel
private theorem p82_4 : Two.layer book82 job82 false 4 = true := by decide +kernel
private theorem p82_5 : Two.layer book82 job82 false 5 = true := by decide +kernel
private theorem p82_6 : Two.layer book82 job82 false 6 = true := by decide +kernel
private theorem p82_7 : Two.layer book82 job82 false 7 = true := by decide +kernel
private theorem p82_8 : Two.layer book82 job82 false 8 = true := by decide +kernel
private theorem p82_9 : Two.layer book82 job82 false 9 = true := by decide +kernel
private theorem p82_10 : Two.layer book82 job82 false 10 = true := by decide +kernel
private theorem p82_11 : Two.layer book82 job82 false 11 = true := by decide +kernel
private theorem p82_12 : Two.layer book82 job82 false 12 = true := by decide +kernel
private theorem p82_13 : Two.layer book82 job82 false 13 = true := by decide +kernel
private theorem p82_14 : Two.layer book82 job82 false 14 = true := by decide +kernel
private theorem p82_15 : Two.layer book82 job82 false 15 = true := by decide +kernel
private theorem p82_16 : Two.layer book82 job82 false 16 = true := by decide +kernel
private theorem p82_17 : Two.layer book82 job82 false 17 = true := by decide +kernel
private theorem p82_18 : Two.layer book82 job82 false 18 = true := by decide +kernel
private theorem p82_19 : Two.layer book82 job82 false 19 = true := by decide +kernel
private theorem p82_20 : Two.layer book82 job82 false 20 = true := by decide +kernel

theorem scan82 : Two.Scan book82 job82 false :=
  ⟨p82_0,p82_1,p82_2,p82_3,p82_4,p82_5,p82_6,p82_7,p82_8,p82_9,p82_10,p82_11,p82_12,p82_13,p82_14,p82_15,p82_16,p82_17,p82_18,p82_19,p82_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan82
