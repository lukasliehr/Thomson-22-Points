import T22.FaceMarkedOdd
import T22.FaceMarkedData62

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs62 : book62.rates.valid witness62.q job62.mesh job62.rule := by decide +kernel
private theorem p62_0 : Two.layer book62 job62 false 0 = true := by decide +kernel
private theorem p62_1 : Two.layer book62 job62 false 1 = true := by decide +kernel
private theorem p62_2 : Two.layer book62 job62 false 2 = true := by decide +kernel
private theorem p62_3 : Two.layer book62 job62 false 3 = true := by decide +kernel
private theorem p62_4 : Two.layer book62 job62 false 4 = true := by decide +kernel
private theorem p62_5 : Two.layer book62 job62 false 5 = true := by decide +kernel
private theorem p62_6 : Two.layer book62 job62 false 6 = true := by decide +kernel
private theorem p62_7 : Two.layer book62 job62 false 7 = true := by decide +kernel
private theorem p62_8 : Two.layer book62 job62 false 8 = true := by decide +kernel
private theorem p62_9 : Two.layer book62 job62 false 9 = true := by decide +kernel
private theorem p62_10 : Two.layer book62 job62 false 10 = true := by decide +kernel
private theorem p62_11 : Two.layer book62 job62 false 11 = true := by decide +kernel
private theorem p62_12 : Two.layer book62 job62 false 12 = true := by decide +kernel
private theorem p62_13 : Two.layer book62 job62 false 13 = true := by decide +kernel
private theorem p62_14 : Two.layer book62 job62 false 14 = true := by decide +kernel
private theorem p62_15 : Two.layer book62 job62 false 15 = true := by decide +kernel
private theorem p62_16 : Two.layer book62 job62 false 16 = true := by decide +kernel
private theorem p62_17 : Two.layer book62 job62 false 17 = true := by decide +kernel
private theorem p62_18 : Two.layer book62 job62 false 18 = true := by decide +kernel
private theorem p62_19 : Two.layer book62 job62 false 19 = true := by decide +kernel
private theorem p62_20 : Two.layer book62 job62 false 20 = true := by decide +kernel

theorem scan62 : Two.Scan book62 job62 false :=
  ⟨p62_0,p62_1,p62_2,p62_3,p62_4,p62_5,p62_6,p62_7,p62_8,p62_9,p62_10,p62_11,p62_12,p62_13,p62_14,p62_15,p62_16,p62_17,p62_18,p62_19,p62_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan62
