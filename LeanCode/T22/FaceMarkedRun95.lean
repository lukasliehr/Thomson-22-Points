import T22.FaceMarkedOdd
import T22.FaceMarkedData95

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs95 : book95.rates.valid witness95.q job95.mesh job95.rule := by decide +kernel
private theorem p95_0 : Two.layer book95 job95 false 0 = true := by decide +kernel
private theorem p95_1 : Two.layer book95 job95 false 1 = true := by decide +kernel
private theorem p95_2 : Two.layer book95 job95 false 2 = true := by decide +kernel
private theorem p95_3 : Two.layer book95 job95 false 3 = true := by decide +kernel
private theorem p95_4 : Two.layer book95 job95 false 4 = true := by decide +kernel
private theorem p95_5 : Two.layer book95 job95 false 5 = true := by decide +kernel
private theorem p95_6 : Two.layer book95 job95 false 6 = true := by decide +kernel
private theorem p95_7 : Two.layer book95 job95 false 7 = true := by decide +kernel
private theorem p95_8 : Two.layer book95 job95 false 8 = true := by decide +kernel
private theorem p95_9 : Two.layer book95 job95 false 9 = true := by decide +kernel
private theorem p95_10 : Two.layer book95 job95 false 10 = true := by decide +kernel
private theorem p95_11 : Two.layer book95 job95 false 11 = true := by decide +kernel
private theorem p95_12 : Two.layer book95 job95 false 12 = true := by decide +kernel
private theorem p95_13 : Two.layer book95 job95 false 13 = true := by decide +kernel
private theorem p95_14 : Two.layer book95 job95 false 14 = true := by decide +kernel
private theorem p95_15 : Two.layer book95 job95 false 15 = true := by decide +kernel
private theorem p95_16 : Two.layer book95 job95 false 16 = true := by decide +kernel
private theorem p95_17 : Two.layer book95 job95 false 17 = true := by decide +kernel
private theorem p95_18 : Two.layer book95 job95 false 18 = true := by decide +kernel
private theorem p95_19 : Two.layer book95 job95 false 19 = true := by decide +kernel
private theorem p95_20 : Two.layer book95 job95 false 20 = true := by decide +kernel

theorem scan95 : Two.Scan book95 job95 false :=
  ⟨p95_0,p95_1,p95_2,p95_3,p95_4,p95_5,p95_6,p95_7,p95_8,p95_9,p95_10,p95_11,p95_12,p95_13,p95_14,p95_15,p95_16,p95_17,p95_18,p95_19,p95_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan95
