import T22.FaceMarkedSpeed
import T22.FaceMarkedData72

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs72 : book72.rates.valid witness72.q job72.mesh job72.rule := by decide +kernel
private theorem p72_0 : Swift.layer book72 job72 false 0 = true := by decide +kernel
private theorem p72_1 : Swift.layer book72 job72 false 1 = true := by decide +kernel
private theorem p72_2 : Swift.layer book72 job72 false 2 = true := by decide +kernel
private theorem p72_3 : Swift.layer book72 job72 false 3 = true := by decide +kernel
private theorem p72_4 : Swift.layer book72 job72 false 4 = true := by decide +kernel
private theorem p72_5 : Swift.layer book72 job72 false 5 = true := by decide +kernel
private theorem p72_6 : Swift.layer book72 job72 false 6 = true := by decide +kernel
private theorem p72_7 : Swift.layer book72 job72 false 7 = true := by decide +kernel
private theorem p72_8 : Swift.layer book72 job72 false 8 = true := by decide +kernel
private theorem p72_9 : Swift.layer book72 job72 false 9 = true := by decide +kernel
private theorem p72_10 : Swift.layer book72 job72 false 10 = true := by decide +kernel
private theorem p72_11 : Swift.layer book72 job72 false 11 = true := by decide +kernel
private theorem p72_12 : Swift.layer book72 job72 false 12 = true := by decide +kernel
private theorem p72_13 : Swift.layer book72 job72 false 13 = true := by decide +kernel
private theorem p72_14 : Swift.layer book72 job72 false 14 = true := by decide +kernel
private theorem p72_15 : Swift.layer book72 job72 false 15 = true := by decide +kernel
private theorem p72_16 : Swift.layer book72 job72 false 16 = true := by decide +kernel
private theorem p72_17 : Swift.layer book72 job72 false 17 = true := by decide +kernel
private theorem p72_18 : Swift.layer book72 job72 false 18 = true := by decide +kernel
private theorem p72_19 : Swift.layer book72 job72 false 19 = true := by decide +kernel
private theorem p72_20 : Swift.layer book72 job72 false 20 = true := by decide +kernel

theorem scan72 : Swift.Scan book72 job72 false :=
  ⟨p72_0,p72_1,p72_2,p72_3,p72_4,p72_5,p72_6,p72_7,p72_8,p72_9,p72_10,p72_11,p72_12,p72_13,p72_14,p72_15,p72_16,p72_17,p72_18,p72_19,p72_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan72
