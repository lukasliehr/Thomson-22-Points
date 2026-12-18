import T22.FaceMarkedOdd
import T22.FaceMarkedData40

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs40 : book40.rates.valid witness40.q job40.mesh job40.rule := by decide +kernel
private theorem p40_0 : Two.layer book40 job40 false 0 = true := by decide +kernel
private theorem p40_1 : Two.layer book40 job40 false 1 = true := by decide +kernel
private theorem p40_2 : Two.layer book40 job40 false 2 = true := by decide +kernel
private theorem p40_3 : Two.layer book40 job40 false 3 = true := by decide +kernel
private theorem p40_4 : Two.layer book40 job40 false 4 = true := by decide +kernel
private theorem p40_5 : Two.layer book40 job40 false 5 = true := by decide +kernel
private theorem p40_6 : Two.layer book40 job40 false 6 = true := by decide +kernel
private theorem p40_7 : Two.layer book40 job40 false 7 = true := by decide +kernel
private theorem p40_8 : Two.layer book40 job40 false 8 = true := by decide +kernel
private theorem p40_9 : Two.layer book40 job40 false 9 = true := by decide +kernel
private theorem p40_10 : Two.layer book40 job40 false 10 = true := by decide +kernel
private theorem p40_11 : Two.layer book40 job40 false 11 = true := by decide +kernel
private theorem p40_12 : Two.layer book40 job40 false 12 = true := by decide +kernel
private theorem p40_13 : Two.layer book40 job40 false 13 = true := by decide +kernel
private theorem p40_14 : Two.layer book40 job40 false 14 = true := by decide +kernel
private theorem p40_15 : Two.layer book40 job40 false 15 = true := by decide +kernel
private theorem p40_16 : Two.layer book40 job40 false 16 = true := by decide +kernel
private theorem p40_17 : Two.layer book40 job40 false 17 = true := by decide +kernel
private theorem p40_18 : Two.layer book40 job40 false 18 = true := by decide +kernel
private theorem p40_19 : Two.layer book40 job40 false 19 = true := by decide +kernel
private theorem p40_20 : Two.layer book40 job40 false 20 = true := by decide +kernel

theorem scan40 : Two.Scan book40 job40 false :=
  ⟨p40_0,p40_1,p40_2,p40_3,p40_4,p40_5,p40_6,p40_7,p40_8,p40_9,p40_10,p40_11,p40_12,p40_13,p40_14,p40_15,p40_16,p40_17,p40_18,p40_19,p40_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan40
