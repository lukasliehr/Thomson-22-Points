import T22.FaceMarkedSpeed
import T22.FaceMarkedData7

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs7 : book7.rates.valid witness7.q job7.mesh job7.rule := by decide +kernel
private theorem p7_0 : Swift.layer book7 job7 false 0 = true := by decide +kernel
private theorem p7_1 : Swift.layer book7 job7 false 1 = true := by decide +kernel
private theorem p7_2 : Swift.layer book7 job7 false 2 = true := by decide +kernel
private theorem p7_3 : Swift.layer book7 job7 false 3 = true := by decide +kernel
private theorem p7_4 : Swift.layer book7 job7 false 4 = true := by decide +kernel
private theorem p7_5 : Swift.layer book7 job7 false 5 = true := by decide +kernel
private theorem p7_6 : Swift.layer book7 job7 false 6 = true := by decide +kernel
private theorem p7_7 : Swift.layer book7 job7 false 7 = true := by decide +kernel
private theorem p7_8 : Swift.layer book7 job7 false 8 = true := by decide +kernel
private theorem p7_9 : Swift.layer book7 job7 false 9 = true := by decide +kernel
private theorem p7_10 : Swift.layer book7 job7 false 10 = true := by decide +kernel
private theorem p7_11 : Swift.layer book7 job7 false 11 = true := by decide +kernel
private theorem p7_12 : Swift.layer book7 job7 false 12 = true := by decide +kernel
private theorem p7_13 : Swift.layer book7 job7 false 13 = true := by decide +kernel
private theorem p7_14 : Swift.layer book7 job7 false 14 = true := by decide +kernel
private theorem p7_15 : Swift.layer book7 job7 false 15 = true := by decide +kernel
private theorem p7_16 : Swift.layer book7 job7 false 16 = true := by decide +kernel
private theorem p7_17 : Swift.layer book7 job7 false 17 = true := by decide +kernel
private theorem p7_18 : Swift.layer book7 job7 false 18 = true := by decide +kernel
private theorem p7_19 : Swift.layer book7 job7 false 19 = true := by decide +kernel
private theorem p7_20 : Swift.layer book7 job7 false 20 = true := by decide +kernel

theorem scan7 : Swift.Scan book7 job7 false :=
  ⟨p7_0,p7_1,p7_2,p7_3,p7_4,p7_5,p7_6,p7_7,p7_8,p7_9,p7_10,p7_11,p7_12,p7_13,p7_14,p7_15,p7_16,p7_17,p7_18,p7_19,p7_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan7
