import T22.FaceMarkedOdd
import T22.FaceMarkedData80

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs80 : book80.rates.valid witness80.q job80.mesh job80.rule := by decide +kernel
private theorem p80_0 : Two.layer book80 job80 false 0 = true := by decide +kernel
private theorem p80_1 : Two.layer book80 job80 false 1 = true := by decide +kernel
private theorem p80_2 : Two.layer book80 job80 false 2 = true := by decide +kernel
private theorem p80_3 : Two.layer book80 job80 false 3 = true := by decide +kernel
private theorem p80_4 : Two.layer book80 job80 false 4 = true := by decide +kernel
private theorem p80_5 : Two.layer book80 job80 false 5 = true := by decide +kernel
private theorem p80_6 : Two.layer book80 job80 false 6 = true := by decide +kernel
private theorem p80_7 : Two.layer book80 job80 false 7 = true := by decide +kernel
private theorem p80_8 : Two.layer book80 job80 false 8 = true := by decide +kernel
private theorem p80_9 : Two.layer book80 job80 false 9 = true := by decide +kernel
private theorem p80_10 : Two.layer book80 job80 false 10 = true := by decide +kernel
private theorem p80_11 : Two.layer book80 job80 false 11 = true := by decide +kernel
private theorem p80_12 : Two.layer book80 job80 false 12 = true := by decide +kernel
private theorem p80_13 : Two.layer book80 job80 false 13 = true := by decide +kernel
private theorem p80_14 : Two.layer book80 job80 false 14 = true := by decide +kernel
private theorem p80_15 : Two.layer book80 job80 false 15 = true := by decide +kernel
private theorem p80_16 : Two.layer book80 job80 false 16 = true := by decide +kernel
private theorem p80_17 : Two.layer book80 job80 false 17 = true := by decide +kernel
private theorem p80_18 : Two.layer book80 job80 false 18 = true := by decide +kernel
private theorem p80_19 : Two.layer book80 job80 false 19 = true := by decide +kernel
private theorem p80_20 : Two.layer book80 job80 false 20 = true := by decide +kernel

theorem scan80 : Two.Scan book80 job80 false :=
  ⟨p80_0,p80_1,p80_2,p80_3,p80_4,p80_5,p80_6,p80_7,p80_8,p80_9,p80_10,p80_11,p80_12,p80_13,p80_14,p80_15,p80_16,p80_17,p80_18,p80_19,p80_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan80
