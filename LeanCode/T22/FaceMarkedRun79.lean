import T22.FaceMarkedSpeed
import T22.FaceMarkedData79

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs79 : book79.rates.valid witness79.q job79.mesh job79.rule := by decide +kernel
private theorem p79_0 : Swift.layer book79 job79 false 0 = true := by decide +kernel
private theorem p79_1 : Swift.layer book79 job79 false 1 = true := by decide +kernel
private theorem p79_2 : Swift.layer book79 job79 false 2 = true := by decide +kernel
private theorem p79_3 : Swift.layer book79 job79 false 3 = true := by decide +kernel
private theorem p79_4 : Swift.layer book79 job79 false 4 = true := by decide +kernel
private theorem p79_5 : Swift.layer book79 job79 false 5 = true := by decide +kernel
private theorem p79_6 : Swift.layer book79 job79 false 6 = true := by decide +kernel
private theorem p79_7 : Swift.layer book79 job79 false 7 = true := by decide +kernel
private theorem p79_8 : Swift.layer book79 job79 false 8 = true := by decide +kernel
private theorem p79_9 : Swift.layer book79 job79 false 9 = true := by decide +kernel
private theorem p79_10 : Swift.layer book79 job79 false 10 = true := by decide +kernel
private theorem p79_11 : Swift.layer book79 job79 false 11 = true := by decide +kernel
private theorem p79_12 : Swift.layer book79 job79 false 12 = true := by decide +kernel
private theorem p79_13 : Swift.layer book79 job79 false 13 = true := by decide +kernel
private theorem p79_14 : Swift.layer book79 job79 false 14 = true := by decide +kernel
private theorem p79_15 : Swift.layer book79 job79 false 15 = true := by decide +kernel
private theorem p79_16 : Swift.layer book79 job79 false 16 = true := by decide +kernel
private theorem p79_17 : Swift.layer book79 job79 false 17 = true := by decide +kernel
private theorem p79_18 : Swift.layer book79 job79 false 18 = true := by decide +kernel
private theorem p79_19 : Swift.layer book79 job79 false 19 = true := by decide +kernel
private theorem p79_20 : Swift.layer book79 job79 false 20 = true := by decide +kernel

theorem scan79 : Swift.Scan book79 job79 false :=
  ⟨p79_0,p79_1,p79_2,p79_3,p79_4,p79_5,p79_6,p79_7,p79_8,p79_9,p79_10,p79_11,p79_12,p79_13,p79_14,p79_15,p79_16,p79_17,p79_18,p79_19,p79_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan79
