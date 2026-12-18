import T22.FaceMarkedSpeed
import T22.FaceMarkedData49

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs49 : book49.rates.valid witness49.q job49.mesh job49.rule := by decide +kernel
private theorem p49_0 : Swift.layer book49 job49 false 0 = true := by decide +kernel
private theorem p49_1 : Swift.layer book49 job49 false 1 = true := by decide +kernel
private theorem p49_2 : Swift.layer book49 job49 false 2 = true := by decide +kernel
private theorem p49_3 : Swift.layer book49 job49 false 3 = true := by decide +kernel
private theorem p49_4 : Swift.layer book49 job49 false 4 = true := by decide +kernel
private theorem p49_5 : Swift.layer book49 job49 false 5 = true := by decide +kernel
private theorem p49_6 : Swift.layer book49 job49 false 6 = true := by decide +kernel
private theorem p49_7 : Swift.layer book49 job49 false 7 = true := by decide +kernel
private theorem p49_8 : Swift.layer book49 job49 false 8 = true := by decide +kernel
private theorem p49_9 : Swift.layer book49 job49 false 9 = true := by decide +kernel
private theorem p49_10 : Swift.layer book49 job49 false 10 = true := by decide +kernel
private theorem p49_11 : Swift.layer book49 job49 false 11 = true := by decide +kernel
private theorem p49_12 : Swift.layer book49 job49 false 12 = true := by decide +kernel
private theorem p49_13 : Swift.layer book49 job49 false 13 = true := by decide +kernel
private theorem p49_14 : Swift.layer book49 job49 false 14 = true := by decide +kernel
private theorem p49_15 : Swift.layer book49 job49 false 15 = true := by decide +kernel
private theorem p49_16 : Swift.layer book49 job49 false 16 = true := by decide +kernel
private theorem p49_17 : Swift.layer book49 job49 false 17 = true := by decide +kernel
private theorem p49_18 : Swift.layer book49 job49 false 18 = true := by decide +kernel
private theorem p49_19 : Swift.layer book49 job49 false 19 = true := by decide +kernel
private theorem p49_20 : Swift.layer book49 job49 false 20 = true := by decide +kernel

theorem scan49 : Swift.Scan book49 job49 false :=
  ⟨p49_0,p49_1,p49_2,p49_3,p49_4,p49_5,p49_6,p49_7,p49_8,p49_9,p49_10,p49_11,p49_12,p49_13,p49_14,p49_15,p49_16,p49_17,p49_18,p49_19,p49_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan49
