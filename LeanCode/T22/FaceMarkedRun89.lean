import T22.FaceMarkedOdd
import T22.FaceMarkedData89

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs89 : book89.rates.valid witness89.q job89.mesh job89.rule := by decide +kernel
private theorem p89_0 : Two.layer book89 job89 false 0 = true := by decide +kernel
private theorem p89_1 : Two.layer book89 job89 false 1 = true := by decide +kernel
private theorem p89_2 : Two.layer book89 job89 false 2 = true := by decide +kernel
private theorem p89_3 : Two.layer book89 job89 false 3 = true := by decide +kernel
private theorem p89_4 : Two.layer book89 job89 false 4 = true := by decide +kernel
private theorem p89_5 : Two.layer book89 job89 false 5 = true := by decide +kernel
private theorem p89_6 : Two.layer book89 job89 false 6 = true := by decide +kernel
private theorem p89_7 : Two.layer book89 job89 false 7 = true := by decide +kernel
private theorem p89_8 : Two.layer book89 job89 false 8 = true := by decide +kernel
private theorem p89_9 : Two.layer book89 job89 false 9 = true := by decide +kernel
private theorem p89_10 : Two.layer book89 job89 false 10 = true := by decide +kernel
private theorem p89_11 : Two.layer book89 job89 false 11 = true := by decide +kernel
private theorem p89_12 : Two.layer book89 job89 false 12 = true := by decide +kernel
private theorem p89_13 : Two.layer book89 job89 false 13 = true := by decide +kernel
private theorem p89_14 : Two.layer book89 job89 false 14 = true := by decide +kernel
private theorem p89_15 : Two.layer book89 job89 false 15 = true := by decide +kernel
private theorem p89_16 : Two.layer book89 job89 false 16 = true := by decide +kernel
private theorem p89_17 : Two.layer book89 job89 false 17 = true := by decide +kernel
private theorem p89_18 : Two.layer book89 job89 false 18 = true := by decide +kernel
private theorem p89_19 : Two.layer book89 job89 false 19 = true := by decide +kernel
private theorem p89_20 : Two.layer book89 job89 false 20 = true := by decide +kernel

theorem scan89 : Two.Scan book89 job89 false :=
  ⟨p89_0,p89_1,p89_2,p89_3,p89_4,p89_5,p89_6,p89_7,p89_8,p89_9,p89_10,p89_11,p89_12,p89_13,p89_14,p89_15,p89_16,p89_17,p89_18,p89_19,p89_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan89
