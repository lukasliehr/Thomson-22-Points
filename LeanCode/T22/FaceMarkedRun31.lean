import T22.FaceMarkedSpeed
import T22.FaceMarkedData31

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs31 : book31.rates.valid witness31.q job31.mesh job31.rule := by decide +kernel
private theorem p31_0 : Swift.layer book31 job31 false 0 = true := by decide +kernel
private theorem p31_1 : Swift.layer book31 job31 false 1 = true := by decide +kernel
private theorem p31_2 : Swift.layer book31 job31 false 2 = true := by decide +kernel
private theorem p31_3 : Swift.layer book31 job31 false 3 = true := by decide +kernel
private theorem p31_4 : Swift.layer book31 job31 false 4 = true := by decide +kernel
private theorem p31_5 : Swift.layer book31 job31 false 5 = true := by decide +kernel
private theorem p31_6 : Swift.layer book31 job31 false 6 = true := by decide +kernel
private theorem p31_7 : Swift.layer book31 job31 false 7 = true := by decide +kernel
private theorem p31_8 : Swift.layer book31 job31 false 8 = true := by decide +kernel
private theorem p31_9 : Swift.layer book31 job31 false 9 = true := by decide +kernel
private theorem p31_10 : Swift.layer book31 job31 false 10 = true := by decide +kernel
private theorem p31_11 : Swift.layer book31 job31 false 11 = true := by decide +kernel
private theorem p31_12 : Swift.layer book31 job31 false 12 = true := by decide +kernel
private theorem p31_13 : Swift.layer book31 job31 false 13 = true := by decide +kernel
private theorem p31_14 : Swift.layer book31 job31 false 14 = true := by decide +kernel
private theorem p31_15 : Swift.layer book31 job31 false 15 = true := by decide +kernel
private theorem p31_16 : Swift.layer book31 job31 false 16 = true := by decide +kernel
private theorem p31_17 : Swift.layer book31 job31 false 17 = true := by decide +kernel
private theorem p31_18 : Swift.layer book31 job31 false 18 = true := by decide +kernel
private theorem p31_19 : Swift.layer book31 job31 false 19 = true := by decide +kernel
private theorem p31_20 : Swift.layer book31 job31 false 20 = true := by decide +kernel

theorem scan31 : Swift.Scan book31 job31 false :=
  ⟨p31_0,p31_1,p31_2,p31_3,p31_4,p31_5,p31_6,p31_7,p31_8,p31_9,p31_10,p31_11,p31_12,p31_13,p31_14,p31_15,p31_16,p31_17,p31_18,p31_19,p31_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan31
