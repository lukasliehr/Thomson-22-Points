import T22.FaceMarkedSpeed
import T22.FaceMarkedData41

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs41 : book41.rates.valid witness41.q job41.mesh job41.rule := by decide +kernel
private theorem p41_0 : Swift.layer book41 job41 false 0 = true := by decide +kernel
private theorem p41_1 : Swift.layer book41 job41 false 1 = true := by decide +kernel
private theorem p41_2 : Swift.layer book41 job41 false 2 = true := by decide +kernel
private theorem p41_3 : Swift.layer book41 job41 false 3 = true := by decide +kernel
private theorem p41_4 : Swift.layer book41 job41 false 4 = true := by decide +kernel
private theorem p41_5 : Swift.layer book41 job41 false 5 = true := by decide +kernel
private theorem p41_6 : Swift.layer book41 job41 false 6 = true := by decide +kernel
private theorem p41_7 : Swift.layer book41 job41 false 7 = true := by decide +kernel
private theorem p41_8 : Swift.layer book41 job41 false 8 = true := by decide +kernel
private theorem p41_9 : Swift.layer book41 job41 false 9 = true := by decide +kernel
private theorem p41_10 : Swift.layer book41 job41 false 10 = true := by decide +kernel
private theorem p41_11 : Swift.layer book41 job41 false 11 = true := by decide +kernel
private theorem p41_12 : Swift.layer book41 job41 false 12 = true := by decide +kernel
private theorem p41_13 : Swift.layer book41 job41 false 13 = true := by decide +kernel
private theorem p41_14 : Swift.layer book41 job41 false 14 = true := by decide +kernel
private theorem p41_15 : Swift.layer book41 job41 false 15 = true := by decide +kernel
private theorem p41_16 : Swift.layer book41 job41 false 16 = true := by decide +kernel
private theorem p41_17 : Swift.layer book41 job41 false 17 = true := by decide +kernel
private theorem p41_18 : Swift.layer book41 job41 false 18 = true := by decide +kernel
private theorem p41_19 : Swift.layer book41 job41 false 19 = true := by decide +kernel
private theorem p41_20 : Swift.layer book41 job41 false 20 = true := by decide +kernel

theorem scan41 : Swift.Scan book41 job41 false :=
  ⟨p41_0,p41_1,p41_2,p41_3,p41_4,p41_5,p41_6,p41_7,p41_8,p41_9,p41_10,p41_11,p41_12,p41_13,p41_14,p41_15,p41_16,p41_17,p41_18,p41_19,p41_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan41
