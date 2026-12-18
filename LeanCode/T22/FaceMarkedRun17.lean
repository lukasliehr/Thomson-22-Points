import T22.FaceMarkedOdd
import T22.FaceMarkedData17

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs17 : book17.rates.valid witness17.q job17.mesh job17.rule := by decide +kernel
private theorem p17_0 : Two.layer book17 job17 false 0 = true := by decide +kernel
private theorem p17_1 : Two.layer book17 job17 false 1 = true := by decide +kernel
private theorem p17_2 : Two.layer book17 job17 false 2 = true := by decide +kernel
private theorem p17_3 : Two.layer book17 job17 false 3 = true := by decide +kernel
private theorem p17_4 : Two.layer book17 job17 false 4 = true := by decide +kernel
private theorem p17_5 : Two.layer book17 job17 false 5 = true := by decide +kernel
private theorem p17_6 : Two.layer book17 job17 false 6 = true := by decide +kernel
private theorem p17_7 : Two.layer book17 job17 false 7 = true := by decide +kernel
private theorem p17_8 : Two.layer book17 job17 false 8 = true := by decide +kernel
private theorem p17_9 : Two.layer book17 job17 false 9 = true := by decide +kernel
private theorem p17_10 : Two.layer book17 job17 false 10 = true := by decide +kernel
private theorem p17_11 : Two.layer book17 job17 false 11 = true := by decide +kernel
private theorem p17_12 : Two.layer book17 job17 false 12 = true := by decide +kernel
private theorem p17_13 : Two.layer book17 job17 false 13 = true := by decide +kernel
private theorem p17_14 : Two.layer book17 job17 false 14 = true := by decide +kernel
private theorem p17_15 : Two.layer book17 job17 false 15 = true := by decide +kernel
private theorem p17_16 : Two.layer book17 job17 false 16 = true := by decide +kernel
private theorem p17_17 : Two.layer book17 job17 false 17 = true := by decide +kernel
private theorem p17_18 : Two.layer book17 job17 false 18 = true := by decide +kernel
private theorem p17_19 : Two.layer book17 job17 false 19 = true := by decide +kernel
private theorem p17_20 : Two.layer book17 job17 false 20 = true := by decide +kernel

theorem scan17 : Two.Scan book17 job17 false :=
  ⟨p17_0,p17_1,p17_2,p17_3,p17_4,p17_5,p17_6,p17_7,p17_8,p17_9,p17_10,p17_11,p17_12,p17_13,p17_14,p17_15,p17_16,p17_17,p17_18,p17_19,p17_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan17
