import T22.FaceMarkedOdd
import T22.FaceMarkedData61

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs61 : book61.rates.valid witness61.q job61.mesh job61.rule := by decide +kernel
private theorem p61_0 : Two.layer book61 job61 false 0 = true := by decide +kernel
private theorem p61_1 : Two.layer book61 job61 false 1 = true := by decide +kernel
private theorem p61_2 : Two.layer book61 job61 false 2 = true := by decide +kernel
private theorem p61_3 : Two.layer book61 job61 false 3 = true := by decide +kernel
private theorem p61_4 : Two.layer book61 job61 false 4 = true := by decide +kernel
private theorem p61_5 : Two.layer book61 job61 false 5 = true := by decide +kernel
private theorem p61_6 : Two.layer book61 job61 false 6 = true := by decide +kernel
private theorem p61_7 : Two.layer book61 job61 false 7 = true := by decide +kernel
private theorem p61_8 : Two.layer book61 job61 false 8 = true := by decide +kernel
private theorem p61_9 : Two.layer book61 job61 false 9 = true := by decide +kernel
private theorem p61_10 : Two.layer book61 job61 false 10 = true := by decide +kernel
private theorem p61_11 : Two.layer book61 job61 false 11 = true := by decide +kernel
private theorem p61_12 : Two.layer book61 job61 false 12 = true := by decide +kernel
private theorem p61_13 : Two.layer book61 job61 false 13 = true := by decide +kernel
private theorem p61_14 : Two.layer book61 job61 false 14 = true := by decide +kernel
private theorem p61_15 : Two.layer book61 job61 false 15 = true := by decide +kernel
private theorem p61_16 : Two.layer book61 job61 false 16 = true := by decide +kernel
private theorem p61_17 : Two.layer book61 job61 false 17 = true := by decide +kernel
private theorem p61_18 : Two.layer book61 job61 false 18 = true := by decide +kernel
private theorem p61_19 : Two.layer book61 job61 false 19 = true := by decide +kernel
private theorem p61_20 : Two.layer book61 job61 false 20 = true := by decide +kernel

theorem scan61 : Two.Scan book61 job61 false :=
  ⟨p61_0,p61_1,p61_2,p61_3,p61_4,p61_5,p61_6,p61_7,p61_8,p61_9,p61_10,p61_11,p61_12,p61_13,p61_14,p61_15,p61_16,p61_17,p61_18,p61_19,p61_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan61
