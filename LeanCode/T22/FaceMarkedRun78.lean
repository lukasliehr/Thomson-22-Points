import T22.FaceMarkedSpeed
import T22.FaceMarkedData78

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs78 : book78.rates.valid witness78.q job78.mesh job78.rule := by decide +kernel
private theorem p78_0 : Swift.layer book78 job78 true 0 = true := by decide +kernel
private theorem p78_1 : Swift.layer book78 job78 true 1 = true := by decide +kernel
private theorem p78_2 : Swift.layer book78 job78 true 2 = true := by decide +kernel
private theorem p78_3 : Swift.layer book78 job78 true 3 = true := by decide +kernel
private theorem p78_4 : Swift.layer book78 job78 true 4 = true := by decide +kernel
private theorem p78_5 : Swift.layer book78 job78 true 5 = true := by decide +kernel
private theorem p78_6 : Swift.layer book78 job78 true 6 = true := by decide +kernel
private theorem p78_7 : Swift.layer book78 job78 true 7 = true := by decide +kernel
private theorem p78_8 : Swift.layer book78 job78 true 8 = true := by decide +kernel
private theorem p78_9 : Swift.layer book78 job78 true 9 = true := by decide +kernel
private theorem p78_10 : Swift.layer book78 job78 true 10 = true := by decide +kernel
private theorem p78_11 : Swift.layer book78 job78 true 11 = true := by decide +kernel
private theorem p78_12 : Swift.layer book78 job78 true 12 = true := by decide +kernel
private theorem p78_13 : Swift.layer book78 job78 true 13 = true := by decide +kernel
private theorem p78_14 : Swift.layer book78 job78 true 14 = true := by decide +kernel
private theorem p78_15 : Swift.layer book78 job78 true 15 = true := by decide +kernel
private theorem p78_16 : Swift.layer book78 job78 true 16 = true := by decide +kernel
private theorem p78_17 : Swift.layer book78 job78 true 17 = true := by decide +kernel
private theorem p78_18 : Swift.layer book78 job78 true 18 = true := by decide +kernel
private theorem p78_19 : Swift.layer book78 job78 true 19 = true := by decide +kernel
private theorem p78_20 : Swift.layer book78 job78 true 20 = true := by decide +kernel

theorem scan78 : Swift.Scan book78 job78 true :=
  ⟨p78_0,p78_1,p78_2,p78_3,p78_4,p78_5,p78_6,p78_7,p78_8,p78_9,p78_10,p78_11,p78_12,p78_13,p78_14,p78_15,p78_16,p78_17,p78_18,p78_19,p78_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan78
