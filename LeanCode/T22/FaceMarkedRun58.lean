import T22.FaceMarkedOdd
import T22.FaceMarkedData58

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs58 : book58.rates.valid witness58.q job58.mesh job58.rule := by decide +kernel
private theorem p58_0 : Two.layer book58 job58 false 0 = true := by decide +kernel
private theorem p58_1 : Two.layer book58 job58 false 1 = true := by decide +kernel
private theorem p58_2 : Two.layer book58 job58 false 2 = true := by decide +kernel
private theorem p58_3 : Two.layer book58 job58 false 3 = true := by decide +kernel
private theorem p58_4 : Two.layer book58 job58 false 4 = true := by decide +kernel
private theorem p58_5 : Two.layer book58 job58 false 5 = true := by decide +kernel
private theorem p58_6 : Two.layer book58 job58 false 6 = true := by decide +kernel
private theorem p58_7 : Two.layer book58 job58 false 7 = true := by decide +kernel
private theorem p58_8 : Two.layer book58 job58 false 8 = true := by decide +kernel
private theorem p58_9 : Two.layer book58 job58 false 9 = true := by decide +kernel
private theorem p58_10 : Two.layer book58 job58 false 10 = true := by decide +kernel
private theorem p58_11 : Two.layer book58 job58 false 11 = true := by decide +kernel
private theorem p58_12 : Two.layer book58 job58 false 12 = true := by decide +kernel
private theorem p58_13 : Two.layer book58 job58 false 13 = true := by decide +kernel
private theorem p58_14 : Two.layer book58 job58 false 14 = true := by decide +kernel
private theorem p58_15 : Two.layer book58 job58 false 15 = true := by decide +kernel
private theorem p58_16 : Two.layer book58 job58 false 16 = true := by decide +kernel
private theorem p58_17 : Two.layer book58 job58 false 17 = true := by decide +kernel
private theorem p58_18 : Two.layer book58 job58 false 18 = true := by decide +kernel
private theorem p58_19 : Two.layer book58 job58 false 19 = true := by decide +kernel
private theorem p58_20 : Two.layer book58 job58 false 20 = true := by decide +kernel

theorem scan58 : Two.Scan book58 job58 false :=
  ⟨p58_0,p58_1,p58_2,p58_3,p58_4,p58_5,p58_6,p58_7,p58_8,p58_9,p58_10,p58_11,p58_12,p58_13,p58_14,p58_15,p58_16,p58_17,p58_18,p58_19,p58_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan58
