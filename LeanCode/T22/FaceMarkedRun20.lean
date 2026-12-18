import T22.FaceMarkedOdd
import T22.FaceMarkedData20

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs20 : book20.rates.valid witness20.q job20.mesh job20.rule := by decide +kernel
private theorem p20_0 : Two.layer book20 job20 false 0 = true := by decide +kernel
private theorem p20_1 : Two.layer book20 job20 false 1 = true := by decide +kernel
private theorem p20_2 : Two.layer book20 job20 false 2 = true := by decide +kernel
private theorem p20_3 : Two.layer book20 job20 false 3 = true := by decide +kernel
private theorem p20_4 : Two.layer book20 job20 false 4 = true := by decide +kernel
private theorem p20_5 : Two.layer book20 job20 false 5 = true := by decide +kernel
private theorem p20_6 : Two.layer book20 job20 false 6 = true := by decide +kernel
private theorem p20_7 : Two.layer book20 job20 false 7 = true := by decide +kernel
private theorem p20_8 : Two.layer book20 job20 false 8 = true := by decide +kernel
private theorem p20_9 : Two.layer book20 job20 false 9 = true := by decide +kernel
private theorem p20_10 : Two.layer book20 job20 false 10 = true := by decide +kernel
private theorem p20_11 : Two.layer book20 job20 false 11 = true := by decide +kernel
private theorem p20_12 : Two.layer book20 job20 false 12 = true := by decide +kernel
private theorem p20_13 : Two.layer book20 job20 false 13 = true := by decide +kernel
private theorem p20_14 : Two.layer book20 job20 false 14 = true := by decide +kernel
private theorem p20_15 : Two.layer book20 job20 false 15 = true := by decide +kernel
private theorem p20_16 : Two.layer book20 job20 false 16 = true := by decide +kernel
private theorem p20_17 : Two.layer book20 job20 false 17 = true := by decide +kernel
private theorem p20_18 : Two.layer book20 job20 false 18 = true := by decide +kernel
private theorem p20_19 : Two.layer book20 job20 false 19 = true := by decide +kernel
private theorem p20_20 : Two.layer book20 job20 false 20 = true := by decide +kernel

theorem scan20 : Two.Scan book20 job20 false :=
  ⟨p20_0,p20_1,p20_2,p20_3,p20_4,p20_5,p20_6,p20_7,p20_8,p20_9,p20_10,p20_11,p20_12,p20_13,p20_14,p20_15,p20_16,p20_17,p20_18,p20_19,p20_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan20
