import T22.FaceMarkedOdd
import T22.FaceMarkedData46

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs46 : book46.rates.valid witness46.q job46.mesh job46.rule := by decide +kernel
private theorem p46_0 : Two.layer book46 job46 false 0 = true := by decide +kernel
private theorem p46_1 : Two.layer book46 job46 false 1 = true := by decide +kernel
private theorem p46_2 : Two.layer book46 job46 false 2 = true := by decide +kernel
private theorem p46_3 : Two.layer book46 job46 false 3 = true := by decide +kernel
private theorem p46_4 : Two.layer book46 job46 false 4 = true := by decide +kernel
private theorem p46_5 : Two.layer book46 job46 false 5 = true := by decide +kernel
private theorem p46_6 : Two.layer book46 job46 false 6 = true := by decide +kernel
private theorem p46_7 : Two.layer book46 job46 false 7 = true := by decide +kernel
private theorem p46_8 : Two.layer book46 job46 false 8 = true := by decide +kernel
private theorem p46_9 : Two.layer book46 job46 false 9 = true := by decide +kernel
private theorem p46_10 : Two.layer book46 job46 false 10 = true := by decide +kernel
private theorem p46_11 : Two.layer book46 job46 false 11 = true := by decide +kernel
private theorem p46_12 : Two.layer book46 job46 false 12 = true := by decide +kernel
private theorem p46_13 : Two.layer book46 job46 false 13 = true := by decide +kernel
private theorem p46_14 : Two.layer book46 job46 false 14 = true := by decide +kernel
private theorem p46_15 : Two.layer book46 job46 false 15 = true := by decide +kernel
private theorem p46_16 : Two.layer book46 job46 false 16 = true := by decide +kernel
private theorem p46_17 : Two.layer book46 job46 false 17 = true := by decide +kernel
private theorem p46_18 : Two.layer book46 job46 false 18 = true := by decide +kernel
private theorem p46_19 : Two.layer book46 job46 false 19 = true := by decide +kernel
private theorem p46_20 : Two.layer book46 job46 false 20 = true := by decide +kernel

theorem scan46 : Two.Scan book46 job46 false :=
  ⟨p46_0,p46_1,p46_2,p46_3,p46_4,p46_5,p46_6,p46_7,p46_8,p46_9,p46_10,p46_11,p46_12,p46_13,p46_14,p46_15,p46_16,p46_17,p46_18,p46_19,p46_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan46
