import T22.FaceMarkedOdd
import T22.FaceMarkedData98

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs98 : book98.rates.valid witness98.q job98.mesh job98.rule := by decide +kernel
private theorem p98_0 : Two.layer book98 job98 false 0 = true := by decide +kernel
private theorem p98_1 : Two.layer book98 job98 false 1 = true := by decide +kernel
private theorem p98_2 : Two.layer book98 job98 false 2 = true := by decide +kernel
private theorem p98_3 : Two.layer book98 job98 false 3 = true := by decide +kernel
private theorem p98_4 : Two.layer book98 job98 false 4 = true := by decide +kernel
private theorem p98_5 : Two.layer book98 job98 false 5 = true := by decide +kernel
private theorem p98_6 : Two.layer book98 job98 false 6 = true := by decide +kernel
private theorem p98_7 : Two.layer book98 job98 false 7 = true := by decide +kernel
private theorem p98_8 : Two.layer book98 job98 false 8 = true := by decide +kernel
private theorem p98_9 : Two.layer book98 job98 false 9 = true := by decide +kernel
private theorem p98_10 : Two.layer book98 job98 false 10 = true := by decide +kernel
private theorem p98_11 : Two.layer book98 job98 false 11 = true := by decide +kernel
private theorem p98_12 : Two.layer book98 job98 false 12 = true := by decide +kernel
private theorem p98_13 : Two.layer book98 job98 false 13 = true := by decide +kernel
private theorem p98_14 : Two.layer book98 job98 false 14 = true := by decide +kernel
private theorem p98_15 : Two.layer book98 job98 false 15 = true := by decide +kernel
private theorem p98_16 : Two.layer book98 job98 false 16 = true := by decide +kernel
private theorem p98_17 : Two.layer book98 job98 false 17 = true := by decide +kernel
private theorem p98_18 : Two.layer book98 job98 false 18 = true := by decide +kernel
private theorem p98_19 : Two.layer book98 job98 false 19 = true := by decide +kernel
private theorem p98_20 : Two.layer book98 job98 false 20 = true := by decide +kernel

theorem scan98 : Two.Scan book98 job98 false :=
  ⟨p98_0,p98_1,p98_2,p98_3,p98_4,p98_5,p98_6,p98_7,p98_8,p98_9,p98_10,p98_11,p98_12,p98_13,p98_14,p98_15,p98_16,p98_17,p98_18,p98_19,p98_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan98
