import T22.FaceMarkedOdd
import T22.FaceMarkedData29

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs29 : book29.rates.valid witness29.q job29.mesh job29.rule := by decide +kernel
private theorem p29_0 : Two.layer book29 job29 false 0 = true := by decide +kernel
private theorem p29_1 : Two.layer book29 job29 false 1 = true := by decide +kernel
private theorem p29_2 : Two.layer book29 job29 false 2 = true := by decide +kernel
private theorem p29_3 : Two.layer book29 job29 false 3 = true := by decide +kernel
private theorem p29_4 : Two.layer book29 job29 false 4 = true := by decide +kernel
private theorem p29_5 : Two.layer book29 job29 false 5 = true := by decide +kernel
private theorem p29_6 : Two.layer book29 job29 false 6 = true := by decide +kernel
private theorem p29_7 : Two.layer book29 job29 false 7 = true := by decide +kernel
private theorem p29_8 : Two.layer book29 job29 false 8 = true := by decide +kernel
private theorem p29_9 : Two.layer book29 job29 false 9 = true := by decide +kernel
private theorem p29_10 : Two.layer book29 job29 false 10 = true := by decide +kernel
private theorem p29_11 : Two.layer book29 job29 false 11 = true := by decide +kernel
private theorem p29_12 : Two.layer book29 job29 false 12 = true := by decide +kernel
private theorem p29_13 : Two.layer book29 job29 false 13 = true := by decide +kernel
private theorem p29_14 : Two.layer book29 job29 false 14 = true := by decide +kernel
private theorem p29_15 : Two.layer book29 job29 false 15 = true := by decide +kernel
private theorem p29_16 : Two.layer book29 job29 false 16 = true := by decide +kernel
private theorem p29_17 : Two.layer book29 job29 false 17 = true := by decide +kernel
private theorem p29_18 : Two.layer book29 job29 false 18 = true := by decide +kernel
private theorem p29_19 : Two.layer book29 job29 false 19 = true := by decide +kernel
private theorem p29_20 : Two.layer book29 job29 false 20 = true := by decide +kernel

theorem scan29 : Two.Scan book29 job29 false :=
  ⟨p29_0,p29_1,p29_2,p29_3,p29_4,p29_5,p29_6,p29_7,p29_8,p29_9,p29_10,p29_11,p29_12,p29_13,p29_14,p29_15,p29_16,p29_17,p29_18,p29_19,p29_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan29
