import T22.FaceMarkedOdd
import T22.FaceMarkedData96

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs96 : book96.rates.valid witness96.q job96.mesh job96.rule := by decide +kernel
private theorem p96_0 : Two.layer book96 job96 false 0 = true := by decide +kernel
private theorem p96_1 : Two.layer book96 job96 false 1 = true := by decide +kernel
private theorem p96_2 : Two.layer book96 job96 false 2 = true := by decide +kernel
private theorem p96_3 : Two.layer book96 job96 false 3 = true := by decide +kernel
private theorem p96_4 : Two.layer book96 job96 false 4 = true := by decide +kernel
private theorem p96_5 : Two.layer book96 job96 false 5 = true := by decide +kernel
private theorem p96_6 : Two.layer book96 job96 false 6 = true := by decide +kernel
private theorem p96_7 : Two.layer book96 job96 false 7 = true := by decide +kernel
private theorem p96_8 : Two.layer book96 job96 false 8 = true := by decide +kernel
private theorem p96_9 : Two.layer book96 job96 false 9 = true := by decide +kernel
private theorem p96_10 : Two.layer book96 job96 false 10 = true := by decide +kernel
private theorem p96_11 : Two.layer book96 job96 false 11 = true := by decide +kernel
private theorem p96_12 : Two.layer book96 job96 false 12 = true := by decide +kernel
private theorem p96_13 : Two.layer book96 job96 false 13 = true := by decide +kernel
private theorem p96_14 : Two.layer book96 job96 false 14 = true := by decide +kernel
private theorem p96_15 : Two.layer book96 job96 false 15 = true := by decide +kernel
private theorem p96_16 : Two.layer book96 job96 false 16 = true := by decide +kernel
private theorem p96_17 : Two.layer book96 job96 false 17 = true := by decide +kernel
private theorem p96_18 : Two.layer book96 job96 false 18 = true := by decide +kernel
private theorem p96_19 : Two.layer book96 job96 false 19 = true := by decide +kernel
private theorem p96_20 : Two.layer book96 job96 false 20 = true := by decide +kernel

theorem scan96 : Two.Scan book96 job96 false :=
  ⟨p96_0,p96_1,p96_2,p96_3,p96_4,p96_5,p96_6,p96_7,p96_8,p96_9,p96_10,p96_11,p96_12,p96_13,p96_14,p96_15,p96_16,p96_17,p96_18,p96_19,p96_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan96
