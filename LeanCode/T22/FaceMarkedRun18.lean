import T22.FaceMarkedOdd
import T22.FaceMarkedData18

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs18 : book18.rates.valid witness18.q job18.mesh job18.rule := by decide +kernel
private theorem p18_0 : Two.layer book18 job18 false 0 = true := by decide +kernel
private theorem p18_1 : Two.layer book18 job18 false 1 = true := by decide +kernel
private theorem p18_2 : Two.layer book18 job18 false 2 = true := by decide +kernel
private theorem p18_3 : Two.layer book18 job18 false 3 = true := by decide +kernel
private theorem p18_4 : Two.layer book18 job18 false 4 = true := by decide +kernel
private theorem p18_5 : Two.layer book18 job18 false 5 = true := by decide +kernel
private theorem p18_6 : Two.layer book18 job18 false 6 = true := by decide +kernel
private theorem p18_7 : Two.layer book18 job18 false 7 = true := by decide +kernel
private theorem p18_8 : Two.layer book18 job18 false 8 = true := by decide +kernel
private theorem p18_9 : Two.layer book18 job18 false 9 = true := by decide +kernel
private theorem p18_10 : Two.layer book18 job18 false 10 = true := by decide +kernel
private theorem p18_11 : Two.layer book18 job18 false 11 = true := by decide +kernel
private theorem p18_12 : Two.layer book18 job18 false 12 = true := by decide +kernel
private theorem p18_13 : Two.layer book18 job18 false 13 = true := by decide +kernel
private theorem p18_14 : Two.layer book18 job18 false 14 = true := by decide +kernel
private theorem p18_15 : Two.layer book18 job18 false 15 = true := by decide +kernel
private theorem p18_16 : Two.layer book18 job18 false 16 = true := by decide +kernel
private theorem p18_17 : Two.layer book18 job18 false 17 = true := by decide +kernel
private theorem p18_18 : Two.layer book18 job18 false 18 = true := by decide +kernel
private theorem p18_19 : Two.layer book18 job18 false 19 = true := by decide +kernel
private theorem p18_20 : Two.layer book18 job18 false 20 = true := by decide +kernel

theorem scan18 : Two.Scan book18 job18 false :=
  ⟨p18_0,p18_1,p18_2,p18_3,p18_4,p18_5,p18_6,p18_7,p18_8,p18_9,p18_10,p18_11,p18_12,p18_13,p18_14,p18_15,p18_16,p18_17,p18_18,p18_19,p18_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan18
