import T22.FaceMarkedSpeed
import T22.FaceMarkedData26

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs26 : book26.rates.valid witness26.q job26.mesh job26.rule := by decide +kernel
private theorem p26_0 : Swift.layer book26 job26 false 0 = true := by decide +kernel
private theorem p26_1 : Swift.layer book26 job26 false 1 = true := by decide +kernel
private theorem p26_2 : Swift.layer book26 job26 false 2 = true := by decide +kernel
private theorem p26_3 : Swift.layer book26 job26 false 3 = true := by decide +kernel
private theorem p26_4 : Swift.layer book26 job26 false 4 = true := by decide +kernel
private theorem p26_5 : Swift.layer book26 job26 false 5 = true := by decide +kernel
private theorem p26_6 : Swift.layer book26 job26 false 6 = true := by decide +kernel
private theorem p26_7 : Swift.layer book26 job26 false 7 = true := by decide +kernel
private theorem p26_8 : Swift.layer book26 job26 false 8 = true := by decide +kernel
private theorem p26_9 : Swift.layer book26 job26 false 9 = true := by decide +kernel
private theorem p26_10 : Swift.layer book26 job26 false 10 = true := by decide +kernel
private theorem p26_11 : Swift.layer book26 job26 false 11 = true := by decide +kernel
private theorem p26_12 : Swift.layer book26 job26 false 12 = true := by decide +kernel
private theorem p26_13 : Swift.layer book26 job26 false 13 = true := by decide +kernel
private theorem p26_14 : Swift.layer book26 job26 false 14 = true := by decide +kernel
private theorem p26_15 : Swift.layer book26 job26 false 15 = true := by decide +kernel
private theorem p26_16 : Swift.layer book26 job26 false 16 = true := by decide +kernel
private theorem p26_17 : Swift.layer book26 job26 false 17 = true := by decide +kernel
private theorem p26_18 : Swift.layer book26 job26 false 18 = true := by decide +kernel
private theorem p26_19 : Swift.layer book26 job26 false 19 = true := by decide +kernel
private theorem p26_20 : Swift.layer book26 job26 false 20 = true := by decide +kernel

theorem scan26 : Swift.Scan book26 job26 false :=
  ⟨p26_0,p26_1,p26_2,p26_3,p26_4,p26_5,p26_6,p26_7,p26_8,p26_9,p26_10,p26_11,p26_12,p26_13,p26_14,p26_15,p26_16,p26_17,p26_18,p26_19,p26_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan26
