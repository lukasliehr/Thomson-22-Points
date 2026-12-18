import T22.FaceMarkedOdd
import T22.FaceMarkedData39

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs39 : book39.rates.valid witness39.q job39.mesh job39.rule := by decide +kernel
private theorem p39_0 : Two.layer book39 job39 false 0 = true := by decide +kernel
private theorem p39_1 : Two.layer book39 job39 false 1 = true := by decide +kernel
private theorem p39_2 : Two.layer book39 job39 false 2 = true := by decide +kernel
private theorem p39_3 : Two.layer book39 job39 false 3 = true := by decide +kernel
private theorem p39_4 : Two.layer book39 job39 false 4 = true := by decide +kernel
private theorem p39_5 : Two.layer book39 job39 false 5 = true := by decide +kernel
private theorem p39_6 : Two.layer book39 job39 false 6 = true := by decide +kernel
private theorem p39_7 : Two.layer book39 job39 false 7 = true := by decide +kernel
private theorem p39_8 : Two.layer book39 job39 false 8 = true := by decide +kernel
private theorem p39_9 : Two.layer book39 job39 false 9 = true := by decide +kernel
private theorem p39_10 : Two.layer book39 job39 false 10 = true := by decide +kernel
private theorem p39_11 : Two.layer book39 job39 false 11 = true := by decide +kernel
private theorem p39_12 : Two.layer book39 job39 false 12 = true := by decide +kernel
private theorem p39_13 : Two.layer book39 job39 false 13 = true := by decide +kernel
private theorem p39_14 : Two.layer book39 job39 false 14 = true := by decide +kernel
private theorem p39_15 : Two.layer book39 job39 false 15 = true := by decide +kernel
private theorem p39_16 : Two.layer book39 job39 false 16 = true := by decide +kernel
private theorem p39_17 : Two.layer book39 job39 false 17 = true := by decide +kernel
private theorem p39_18 : Two.layer book39 job39 false 18 = true := by decide +kernel
private theorem p39_19 : Two.layer book39 job39 false 19 = true := by decide +kernel
private theorem p39_20 : Two.layer book39 job39 false 20 = true := by decide +kernel

theorem scan39 : Two.Scan book39 job39 false :=
  ⟨p39_0,p39_1,p39_2,p39_3,p39_4,p39_5,p39_6,p39_7,p39_8,p39_9,p39_10,p39_11,p39_12,p39_13,p39_14,p39_15,p39_16,p39_17,p39_18,p39_19,p39_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan39
