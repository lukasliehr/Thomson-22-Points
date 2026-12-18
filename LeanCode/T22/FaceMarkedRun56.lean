import T22.FaceMarkedOdd
import T22.FaceMarkedData56

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs56 : book56.rates.valid witness56.q job56.mesh job56.rule := by decide +kernel
private theorem p56_0 : Two.layer book56 job56 false 0 = true := by decide +kernel
private theorem p56_1 : Two.layer book56 job56 false 1 = true := by decide +kernel
private theorem p56_2 : Two.layer book56 job56 false 2 = true := by decide +kernel
private theorem p56_3 : Two.layer book56 job56 false 3 = true := by decide +kernel
private theorem p56_4 : Two.layer book56 job56 false 4 = true := by decide +kernel
private theorem p56_5 : Two.layer book56 job56 false 5 = true := by decide +kernel
private theorem p56_6 : Two.layer book56 job56 false 6 = true := by decide +kernel
private theorem p56_7 : Two.layer book56 job56 false 7 = true := by decide +kernel
private theorem p56_8 : Two.layer book56 job56 false 8 = true := by decide +kernel
private theorem p56_9 : Two.layer book56 job56 false 9 = true := by decide +kernel
private theorem p56_10 : Two.layer book56 job56 false 10 = true := by decide +kernel
private theorem p56_11 : Two.layer book56 job56 false 11 = true := by decide +kernel
private theorem p56_12 : Two.layer book56 job56 false 12 = true := by decide +kernel
private theorem p56_13 : Two.layer book56 job56 false 13 = true := by decide +kernel
private theorem p56_14 : Two.layer book56 job56 false 14 = true := by decide +kernel
private theorem p56_15 : Two.layer book56 job56 false 15 = true := by decide +kernel
private theorem p56_16 : Two.layer book56 job56 false 16 = true := by decide +kernel
private theorem p56_17 : Two.layer book56 job56 false 17 = true := by decide +kernel
private theorem p56_18 : Two.layer book56 job56 false 18 = true := by decide +kernel
private theorem p56_19 : Two.layer book56 job56 false 19 = true := by decide +kernel
private theorem p56_20 : Two.layer book56 job56 false 20 = true := by decide +kernel

theorem scan56 : Two.Scan book56 job56 false :=
  ⟨p56_0,p56_1,p56_2,p56_3,p56_4,p56_5,p56_6,p56_7,p56_8,p56_9,p56_10,p56_11,p56_12,p56_13,p56_14,p56_15,p56_16,p56_17,p56_18,p56_19,p56_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan56
