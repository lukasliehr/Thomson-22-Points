import T22.FaceMarkedOdd
import T22.FaceMarkedData24

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs24 : book24.rates.valid witness24.q job24.mesh job24.rule := by decide +kernel
private theorem p24_0 : Two.layer book24 job24 false 0 = true := by decide +kernel
private theorem p24_1 : Two.layer book24 job24 false 1 = true := by decide +kernel
private theorem p24_2 : Two.layer book24 job24 false 2 = true := by decide +kernel
private theorem p24_3 : Two.layer book24 job24 false 3 = true := by decide +kernel
private theorem p24_4 : Two.layer book24 job24 false 4 = true := by decide +kernel
private theorem p24_5 : Two.layer book24 job24 false 5 = true := by decide +kernel
private theorem p24_6 : Two.layer book24 job24 false 6 = true := by decide +kernel
private theorem p24_7 : Two.layer book24 job24 false 7 = true := by decide +kernel
private theorem p24_8 : Two.layer book24 job24 false 8 = true := by decide +kernel
private theorem p24_9 : Two.layer book24 job24 false 9 = true := by decide +kernel
private theorem p24_10 : Two.layer book24 job24 false 10 = true := by decide +kernel
private theorem p24_11 : Two.layer book24 job24 false 11 = true := by decide +kernel
private theorem p24_12 : Two.layer book24 job24 false 12 = true := by decide +kernel
private theorem p24_13 : Two.layer book24 job24 false 13 = true := by decide +kernel
private theorem p24_14 : Two.layer book24 job24 false 14 = true := by decide +kernel
private theorem p24_15 : Two.layer book24 job24 false 15 = true := by decide +kernel
private theorem p24_16 : Two.layer book24 job24 false 16 = true := by decide +kernel
private theorem p24_17 : Two.layer book24 job24 false 17 = true := by decide +kernel
private theorem p24_18 : Two.layer book24 job24 false 18 = true := by decide +kernel
private theorem p24_19 : Two.layer book24 job24 false 19 = true := by decide +kernel
private theorem p24_20 : Two.layer book24 job24 false 20 = true := by decide +kernel

theorem scan24 : Two.Scan book24 job24 false :=
  ⟨p24_0,p24_1,p24_2,p24_3,p24_4,p24_5,p24_6,p24_7,p24_8,p24_9,p24_10,p24_11,p24_12,p24_13,p24_14,p24_15,p24_16,p24_17,p24_18,p24_19,p24_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan24
