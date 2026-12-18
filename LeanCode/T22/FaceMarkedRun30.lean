import T22.FaceMarkedOdd
import T22.FaceMarkedData30

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs30 : book30.rates.valid witness30.q job30.mesh job30.rule := by decide +kernel
private theorem p30_0 : Two.layer book30 job30 false 0 = true := by decide +kernel
private theorem p30_1 : Two.layer book30 job30 false 1 = true := by decide +kernel
private theorem p30_2 : Two.layer book30 job30 false 2 = true := by decide +kernel
private theorem p30_3 : Two.layer book30 job30 false 3 = true := by decide +kernel
private theorem p30_4 : Two.layer book30 job30 false 4 = true := by decide +kernel
private theorem p30_5 : Two.layer book30 job30 false 5 = true := by decide +kernel
private theorem p30_6 : Two.layer book30 job30 false 6 = true := by decide +kernel
private theorem p30_7 : Two.layer book30 job30 false 7 = true := by decide +kernel
private theorem p30_8 : Two.layer book30 job30 false 8 = true := by decide +kernel
private theorem p30_9 : Two.layer book30 job30 false 9 = true := by decide +kernel
private theorem p30_10 : Two.layer book30 job30 false 10 = true := by decide +kernel
private theorem p30_11 : Two.layer book30 job30 false 11 = true := by decide +kernel
private theorem p30_12 : Two.layer book30 job30 false 12 = true := by decide +kernel
private theorem p30_13 : Two.layer book30 job30 false 13 = true := by decide +kernel
private theorem p30_14 : Two.layer book30 job30 false 14 = true := by decide +kernel
private theorem p30_15 : Two.layer book30 job30 false 15 = true := by decide +kernel
private theorem p30_16 : Two.layer book30 job30 false 16 = true := by decide +kernel
private theorem p30_17 : Two.layer book30 job30 false 17 = true := by decide +kernel
private theorem p30_18 : Two.layer book30 job30 false 18 = true := by decide +kernel
private theorem p30_19 : Two.layer book30 job30 false 19 = true := by decide +kernel
private theorem p30_20 : Two.layer book30 job30 false 20 = true := by decide +kernel

theorem scan30 : Two.Scan book30 job30 false :=
  ⟨p30_0,p30_1,p30_2,p30_3,p30_4,p30_5,p30_6,p30_7,p30_8,p30_9,p30_10,p30_11,p30_12,p30_13,p30_14,p30_15,p30_16,p30_17,p30_18,p30_19,p30_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan30
