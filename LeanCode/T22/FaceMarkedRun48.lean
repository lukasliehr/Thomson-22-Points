import T22.FaceMarkedOdd
import T22.FaceMarkedData48

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs48 : book48.rates.valid witness48.q job48.mesh job48.rule := by decide +kernel
private theorem p48_0 : Two.layer book48 job48 false 0 = true := by decide +kernel
private theorem p48_1 : Two.layer book48 job48 false 1 = true := by decide +kernel
private theorem p48_2 : Two.layer book48 job48 false 2 = true := by decide +kernel
private theorem p48_3 : Two.layer book48 job48 false 3 = true := by decide +kernel
private theorem p48_4 : Two.layer book48 job48 false 4 = true := by decide +kernel
private theorem p48_5 : Two.layer book48 job48 false 5 = true := by decide +kernel
private theorem p48_6 : Two.layer book48 job48 false 6 = true := by decide +kernel
private theorem p48_7 : Two.layer book48 job48 false 7 = true := by decide +kernel
private theorem p48_8 : Two.layer book48 job48 false 8 = true := by decide +kernel
private theorem p48_9 : Two.layer book48 job48 false 9 = true := by decide +kernel
private theorem p48_10 : Two.layer book48 job48 false 10 = true := by decide +kernel
private theorem p48_11 : Two.layer book48 job48 false 11 = true := by decide +kernel
private theorem p48_12 : Two.layer book48 job48 false 12 = true := by decide +kernel
private theorem p48_13 : Two.layer book48 job48 false 13 = true := by decide +kernel
private theorem p48_14 : Two.layer book48 job48 false 14 = true := by decide +kernel
private theorem p48_15 : Two.layer book48 job48 false 15 = true := by decide +kernel
private theorem p48_16 : Two.layer book48 job48 false 16 = true := by decide +kernel
private theorem p48_17 : Two.layer book48 job48 false 17 = true := by decide +kernel
private theorem p48_18 : Two.layer book48 job48 false 18 = true := by decide +kernel
private theorem p48_19 : Two.layer book48 job48 false 19 = true := by decide +kernel
private theorem p48_20 : Two.layer book48 job48 false 20 = true := by decide +kernel

theorem scan48 : Two.Scan book48 job48 false :=
  ⟨p48_0,p48_1,p48_2,p48_3,p48_4,p48_5,p48_6,p48_7,p48_8,p48_9,p48_10,p48_11,p48_12,p48_13,p48_14,p48_15,p48_16,p48_17,p48_18,p48_19,p48_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan48
