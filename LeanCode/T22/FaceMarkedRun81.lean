import T22.FaceMarkedOdd
import T22.FaceMarkedData81

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs81 : book81.rates.valid witness81.q job81.mesh job81.rule := by decide +kernel
private theorem p81_0 : Two.layer book81 job81 false 0 = true := by decide +kernel
private theorem p81_1 : Two.layer book81 job81 false 1 = true := by decide +kernel
private theorem p81_2 : Two.layer book81 job81 false 2 = true := by decide +kernel
private theorem p81_3 : Two.layer book81 job81 false 3 = true := by decide +kernel
private theorem p81_4 : Two.layer book81 job81 false 4 = true := by decide +kernel
private theorem p81_5 : Two.layer book81 job81 false 5 = true := by decide +kernel
private theorem p81_6 : Two.layer book81 job81 false 6 = true := by decide +kernel
private theorem p81_7 : Two.layer book81 job81 false 7 = true := by decide +kernel
private theorem p81_8 : Two.layer book81 job81 false 8 = true := by decide +kernel
private theorem p81_9 : Two.layer book81 job81 false 9 = true := by decide +kernel
private theorem p81_10 : Two.layer book81 job81 false 10 = true := by decide +kernel
private theorem p81_11 : Two.layer book81 job81 false 11 = true := by decide +kernel
private theorem p81_12 : Two.layer book81 job81 false 12 = true := by decide +kernel
private theorem p81_13 : Two.layer book81 job81 false 13 = true := by decide +kernel
private theorem p81_14 : Two.layer book81 job81 false 14 = true := by decide +kernel
private theorem p81_15 : Two.layer book81 job81 false 15 = true := by decide +kernel
private theorem p81_16 : Two.layer book81 job81 false 16 = true := by decide +kernel
private theorem p81_17 : Two.layer book81 job81 false 17 = true := by decide +kernel
private theorem p81_18 : Two.layer book81 job81 false 18 = true := by decide +kernel
private theorem p81_19 : Two.layer book81 job81 false 19 = true := by decide +kernel
private theorem p81_20 : Two.layer book81 job81 false 20 = true := by decide +kernel

theorem scan81 : Two.Scan book81 job81 false :=
  ⟨p81_0,p81_1,p81_2,p81_3,p81_4,p81_5,p81_6,p81_7,p81_8,p81_9,p81_10,p81_11,p81_12,p81_13,p81_14,p81_15,p81_16,p81_17,p81_18,p81_19,p81_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan81
