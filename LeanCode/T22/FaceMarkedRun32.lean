import T22.FaceMarkedOdd
import T22.FaceMarkedData32

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs32 : book32.rates.valid witness32.q job32.mesh job32.rule := by decide +kernel
private theorem p32_0 : Two.layer book32 job32 false 0 = true := by decide +kernel
private theorem p32_1 : Two.layer book32 job32 false 1 = true := by decide +kernel
private theorem p32_2 : Two.layer book32 job32 false 2 = true := by decide +kernel
private theorem p32_3 : Two.layer book32 job32 false 3 = true := by decide +kernel
private theorem p32_4 : Two.layer book32 job32 false 4 = true := by decide +kernel
private theorem p32_5 : Two.layer book32 job32 false 5 = true := by decide +kernel
private theorem p32_6 : Two.layer book32 job32 false 6 = true := by decide +kernel
private theorem p32_7 : Two.layer book32 job32 false 7 = true := by decide +kernel
private theorem p32_8 : Two.layer book32 job32 false 8 = true := by decide +kernel
private theorem p32_9 : Two.layer book32 job32 false 9 = true := by decide +kernel
private theorem p32_10 : Two.layer book32 job32 false 10 = true := by decide +kernel
private theorem p32_11 : Two.layer book32 job32 false 11 = true := by decide +kernel
private theorem p32_12 : Two.layer book32 job32 false 12 = true := by decide +kernel
private theorem p32_13 : Two.layer book32 job32 false 13 = true := by decide +kernel
private theorem p32_14 : Two.layer book32 job32 false 14 = true := by decide +kernel
private theorem p32_15 : Two.layer book32 job32 false 15 = true := by decide +kernel
private theorem p32_16 : Two.layer book32 job32 false 16 = true := by decide +kernel
private theorem p32_17 : Two.layer book32 job32 false 17 = true := by decide +kernel
private theorem p32_18 : Two.layer book32 job32 false 18 = true := by decide +kernel
private theorem p32_19 : Two.layer book32 job32 false 19 = true := by decide +kernel
private theorem p32_20 : Two.layer book32 job32 false 20 = true := by decide +kernel

theorem scan32 : Two.Scan book32 job32 false :=
  ⟨p32_0,p32_1,p32_2,p32_3,p32_4,p32_5,p32_6,p32_7,p32_8,p32_9,p32_10,p32_11,p32_12,p32_13,p32_14,p32_15,p32_16,p32_17,p32_18,p32_19,p32_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan32
