import T22.FaceMarkedOdd
import T22.FaceMarkedData45

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs45 : book45.rates.valid witness45.q job45.mesh job45.rule := by decide +kernel
private theorem p45_0 : Two.layer book45 job45 false 0 = true := by decide +kernel
private theorem p45_1 : Two.layer book45 job45 false 1 = true := by decide +kernel
private theorem p45_2 : Two.layer book45 job45 false 2 = true := by decide +kernel
private theorem p45_3 : Two.layer book45 job45 false 3 = true := by decide +kernel
private theorem p45_4 : Two.layer book45 job45 false 4 = true := by decide +kernel
private theorem p45_5 : Two.layer book45 job45 false 5 = true := by decide +kernel
private theorem p45_6 : Two.layer book45 job45 false 6 = true := by decide +kernel
private theorem p45_7 : Two.layer book45 job45 false 7 = true := by decide +kernel
private theorem p45_8 : Two.layer book45 job45 false 8 = true := by decide +kernel
private theorem p45_9 : Two.layer book45 job45 false 9 = true := by decide +kernel
private theorem p45_10 : Two.layer book45 job45 false 10 = true := by decide +kernel
private theorem p45_11 : Two.layer book45 job45 false 11 = true := by decide +kernel
private theorem p45_12 : Two.layer book45 job45 false 12 = true := by decide +kernel
private theorem p45_13 : Two.layer book45 job45 false 13 = true := by decide +kernel
private theorem p45_14 : Two.layer book45 job45 false 14 = true := by decide +kernel
private theorem p45_15 : Two.layer book45 job45 false 15 = true := by decide +kernel
private theorem p45_16 : Two.layer book45 job45 false 16 = true := by decide +kernel
private theorem p45_17 : Two.layer book45 job45 false 17 = true := by decide +kernel
private theorem p45_18 : Two.layer book45 job45 false 18 = true := by decide +kernel
private theorem p45_19 : Two.layer book45 job45 false 19 = true := by decide +kernel
private theorem p45_20 : Two.layer book45 job45 false 20 = true := by decide +kernel

theorem scan45 : Two.Scan book45 job45 false :=
  ⟨p45_0,p45_1,p45_2,p45_3,p45_4,p45_5,p45_6,p45_7,p45_8,p45_9,p45_10,p45_11,p45_12,p45_13,p45_14,p45_15,p45_16,p45_17,p45_18,p45_19,p45_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan45
