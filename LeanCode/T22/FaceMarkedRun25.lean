import T22.FaceMarkedOdd
import T22.FaceMarkedData25

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs25 : book25.rates.valid witness25.q job25.mesh job25.rule := by decide +kernel
private theorem p25_0 : Two.layer book25 job25 false 0 = true := by decide +kernel
private theorem p25_1 : Two.layer book25 job25 false 1 = true := by decide +kernel
private theorem p25_2 : Two.layer book25 job25 false 2 = true := by decide +kernel
private theorem p25_3 : Two.layer book25 job25 false 3 = true := by decide +kernel
private theorem p25_4 : Two.layer book25 job25 false 4 = true := by decide +kernel
private theorem p25_5 : Two.layer book25 job25 false 5 = true := by decide +kernel
private theorem p25_6 : Two.layer book25 job25 false 6 = true := by decide +kernel
private theorem p25_7 : Two.layer book25 job25 false 7 = true := by decide +kernel
private theorem p25_8 : Two.layer book25 job25 false 8 = true := by decide +kernel
private theorem p25_9 : Two.layer book25 job25 false 9 = true := by decide +kernel
private theorem p25_10 : Two.layer book25 job25 false 10 = true := by decide +kernel
private theorem p25_11 : Two.layer book25 job25 false 11 = true := by decide +kernel
private theorem p25_12 : Two.layer book25 job25 false 12 = true := by decide +kernel
private theorem p25_13 : Two.layer book25 job25 false 13 = true := by decide +kernel
private theorem p25_14 : Two.layer book25 job25 false 14 = true := by decide +kernel
private theorem p25_15 : Two.layer book25 job25 false 15 = true := by decide +kernel
private theorem p25_16 : Two.layer book25 job25 false 16 = true := by decide +kernel
private theorem p25_17 : Two.layer book25 job25 false 17 = true := by decide +kernel
private theorem p25_18 : Two.layer book25 job25 false 18 = true := by decide +kernel
private theorem p25_19 : Two.layer book25 job25 false 19 = true := by decide +kernel
private theorem p25_20 : Two.layer book25 job25 false 20 = true := by decide +kernel

theorem scan25 : Two.Scan book25 job25 false :=
  ⟨p25_0,p25_1,p25_2,p25_3,p25_4,p25_5,p25_6,p25_7,p25_8,p25_9,p25_10,p25_11,p25_12,p25_13,p25_14,p25_15,p25_16,p25_17,p25_18,p25_19,p25_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan25
