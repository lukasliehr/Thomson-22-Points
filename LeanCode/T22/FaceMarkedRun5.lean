import T22.FaceMarkedOdd
import T22.FaceMarkedData5

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs5 : book5.rates.valid witness5.q job5.mesh job5.rule := by decide +kernel
private theorem p5_0 : Two.layer book5 job5 false 0 = true := by decide +kernel
private theorem p5_1 : Two.layer book5 job5 false 1 = true := by decide +kernel
private theorem p5_2 : Two.layer book5 job5 false 2 = true := by decide +kernel
private theorem p5_3 : Two.layer book5 job5 false 3 = true := by decide +kernel
private theorem p5_4 : Two.layer book5 job5 false 4 = true := by decide +kernel
private theorem p5_5 : Two.layer book5 job5 false 5 = true := by decide +kernel
private theorem p5_6 : Two.layer book5 job5 false 6 = true := by decide +kernel
private theorem p5_7 : Two.layer book5 job5 false 7 = true := by decide +kernel
private theorem p5_8 : Two.layer book5 job5 false 8 = true := by decide +kernel
private theorem p5_9 : Two.layer book5 job5 false 9 = true := by decide +kernel
private theorem p5_10 : Two.layer book5 job5 false 10 = true := by decide +kernel
private theorem p5_11 : Two.layer book5 job5 false 11 = true := by decide +kernel
private theorem p5_12 : Two.layer book5 job5 false 12 = true := by decide +kernel
private theorem p5_13 : Two.layer book5 job5 false 13 = true := by decide +kernel
private theorem p5_14 : Two.layer book5 job5 false 14 = true := by decide +kernel
private theorem p5_15 : Two.layer book5 job5 false 15 = true := by decide +kernel
private theorem p5_16 : Two.layer book5 job5 false 16 = true := by decide +kernel
private theorem p5_17 : Two.layer book5 job5 false 17 = true := by decide +kernel
private theorem p5_18 : Two.layer book5 job5 false 18 = true := by decide +kernel
private theorem p5_19 : Two.layer book5 job5 false 19 = true := by decide +kernel
private theorem p5_20 : Two.layer book5 job5 false 20 = true := by decide +kernel

theorem scan5 : Two.Scan book5 job5 false :=
  ⟨p5_0,p5_1,p5_2,p5_3,p5_4,p5_5,p5_6,p5_7,p5_8,p5_9,p5_10,p5_11,p5_12,p5_13,p5_14,p5_15,p5_16,p5_17,p5_18,p5_19,p5_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan5
