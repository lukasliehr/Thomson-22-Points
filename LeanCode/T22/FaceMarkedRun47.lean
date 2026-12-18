import T22.FaceMarkedOdd
import T22.FaceMarkedData47

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs47 : book47.rates.valid witness47.q job47.mesh job47.rule := by decide +kernel
private theorem p47_0 : Two.layer book47 job47 false 0 = true := by decide +kernel
private theorem p47_1 : Two.layer book47 job47 false 1 = true := by decide +kernel
private theorem p47_2 : Two.layer book47 job47 false 2 = true := by decide +kernel
private theorem p47_3 : Two.layer book47 job47 false 3 = true := by decide +kernel
private theorem p47_4 : Two.layer book47 job47 false 4 = true := by decide +kernel
private theorem p47_5 : Two.layer book47 job47 false 5 = true := by decide +kernel
private theorem p47_6 : Two.layer book47 job47 false 6 = true := by decide +kernel
private theorem p47_7 : Two.layer book47 job47 false 7 = true := by decide +kernel
private theorem p47_8 : Two.layer book47 job47 false 8 = true := by decide +kernel
private theorem p47_9 : Two.layer book47 job47 false 9 = true := by decide +kernel
private theorem p47_10 : Two.layer book47 job47 false 10 = true := by decide +kernel
private theorem p47_11 : Two.layer book47 job47 false 11 = true := by decide +kernel
private theorem p47_12 : Two.layer book47 job47 false 12 = true := by decide +kernel
private theorem p47_13 : Two.layer book47 job47 false 13 = true := by decide +kernel
private theorem p47_14 : Two.layer book47 job47 false 14 = true := by decide +kernel
private theorem p47_15 : Two.layer book47 job47 false 15 = true := by decide +kernel
private theorem p47_16 : Two.layer book47 job47 false 16 = true := by decide +kernel
private theorem p47_17 : Two.layer book47 job47 false 17 = true := by decide +kernel
private theorem p47_18 : Two.layer book47 job47 false 18 = true := by decide +kernel
private theorem p47_19 : Two.layer book47 job47 false 19 = true := by decide +kernel
private theorem p47_20 : Two.layer book47 job47 false 20 = true := by decide +kernel

theorem scan47 : Two.Scan book47 job47 false :=
  ⟨p47_0,p47_1,p47_2,p47_3,p47_4,p47_5,p47_6,p47_7,p47_8,p47_9,p47_10,p47_11,p47_12,p47_13,p47_14,p47_15,p47_16,p47_17,p47_18,p47_19,p47_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan47
