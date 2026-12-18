import T22.FaceMarkedOdd
import T22.FaceMarkedData63

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs63 : book63.rates.valid witness63.q job63.mesh job63.rule := by decide +kernel
private theorem p63_0 : Two.layer book63 job63 false 0 = true := by decide +kernel
private theorem p63_1 : Two.layer book63 job63 false 1 = true := by decide +kernel
private theorem p63_2 : Two.layer book63 job63 false 2 = true := by decide +kernel
private theorem p63_3 : Two.layer book63 job63 false 3 = true := by decide +kernel
private theorem p63_4 : Two.layer book63 job63 false 4 = true := by decide +kernel
private theorem p63_5 : Two.layer book63 job63 false 5 = true := by decide +kernel
private theorem p63_6 : Two.layer book63 job63 false 6 = true := by decide +kernel
private theorem p63_7 : Two.layer book63 job63 false 7 = true := by decide +kernel
private theorem p63_8 : Two.layer book63 job63 false 8 = true := by decide +kernel
private theorem p63_9 : Two.layer book63 job63 false 9 = true := by decide +kernel
private theorem p63_10 : Two.layer book63 job63 false 10 = true := by decide +kernel
private theorem p63_11 : Two.layer book63 job63 false 11 = true := by decide +kernel
private theorem p63_12 : Two.layer book63 job63 false 12 = true := by decide +kernel
private theorem p63_13 : Two.layer book63 job63 false 13 = true := by decide +kernel
private theorem p63_14 : Two.layer book63 job63 false 14 = true := by decide +kernel
private theorem p63_15 : Two.layer book63 job63 false 15 = true := by decide +kernel
private theorem p63_16 : Two.layer book63 job63 false 16 = true := by decide +kernel
private theorem p63_17 : Two.layer book63 job63 false 17 = true := by decide +kernel
private theorem p63_18 : Two.layer book63 job63 false 18 = true := by decide +kernel
private theorem p63_19 : Two.layer book63 job63 false 19 = true := by decide +kernel
private theorem p63_20 : Two.layer book63 job63 false 20 = true := by decide +kernel

theorem scan63 : Two.Scan book63 job63 false :=
  ⟨p63_0,p63_1,p63_2,p63_3,p63_4,p63_5,p63_6,p63_7,p63_8,p63_9,p63_10,p63_11,p63_12,p63_13,p63_14,p63_15,p63_16,p63_17,p63_18,p63_19,p63_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan63
