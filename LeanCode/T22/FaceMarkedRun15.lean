import T22.FaceMarkedOdd
import T22.FaceMarkedData15

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs15 : book15.rates.valid witness15.q job15.mesh job15.rule := by decide +kernel
private theorem p15_0 : Two.layer book15 job15 false 0 = true := by decide +kernel
private theorem p15_1 : Two.layer book15 job15 false 1 = true := by decide +kernel
private theorem p15_2 : Two.layer book15 job15 false 2 = true := by decide +kernel
private theorem p15_3 : Two.layer book15 job15 false 3 = true := by decide +kernel
private theorem p15_4 : Two.layer book15 job15 false 4 = true := by decide +kernel
private theorem p15_5 : Two.layer book15 job15 false 5 = true := by decide +kernel
private theorem p15_6 : Two.layer book15 job15 false 6 = true := by decide +kernel
private theorem p15_7 : Two.layer book15 job15 false 7 = true := by decide +kernel
private theorem p15_8 : Two.layer book15 job15 false 8 = true := by decide +kernel
private theorem p15_9 : Two.layer book15 job15 false 9 = true := by decide +kernel
private theorem p15_10 : Two.layer book15 job15 false 10 = true := by decide +kernel
private theorem p15_11 : Two.layer book15 job15 false 11 = true := by decide +kernel
private theorem p15_12 : Two.layer book15 job15 false 12 = true := by decide +kernel
private theorem p15_13 : Two.layer book15 job15 false 13 = true := by decide +kernel
private theorem p15_14 : Two.layer book15 job15 false 14 = true := by decide +kernel
private theorem p15_15 : Two.layer book15 job15 false 15 = true := by decide +kernel
private theorem p15_16 : Two.layer book15 job15 false 16 = true := by decide +kernel
private theorem p15_17 : Two.layer book15 job15 false 17 = true := by decide +kernel
private theorem p15_18 : Two.layer book15 job15 false 18 = true := by decide +kernel
private theorem p15_19 : Two.layer book15 job15 false 19 = true := by decide +kernel
private theorem p15_20 : Two.layer book15 job15 false 20 = true := by decide +kernel

theorem scan15 : Two.Scan book15 job15 false :=
  ⟨p15_0,p15_1,p15_2,p15_3,p15_4,p15_5,p15_6,p15_7,p15_8,p15_9,p15_10,p15_11,p15_12,p15_13,p15_14,p15_15,p15_16,p15_17,p15_18,p15_19,p15_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan15
