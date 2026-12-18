import T22.FaceMarkedOdd
import T22.FaceMarkedData19

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs19 : book19.rates.valid witness19.q job19.mesh job19.rule := by decide +kernel
private theorem p19_0 : Two.layer book19 job19 false 0 = true := by decide +kernel
private theorem p19_1 : Two.layer book19 job19 false 1 = true := by decide +kernel
private theorem p19_2 : Two.layer book19 job19 false 2 = true := by decide +kernel
private theorem p19_3 : Two.layer book19 job19 false 3 = true := by decide +kernel
private theorem p19_4 : Two.layer book19 job19 false 4 = true := by decide +kernel
private theorem p19_5 : Two.layer book19 job19 false 5 = true := by decide +kernel
private theorem p19_6 : Two.layer book19 job19 false 6 = true := by decide +kernel
private theorem p19_7 : Two.layer book19 job19 false 7 = true := by decide +kernel
private theorem p19_8 : Two.layer book19 job19 false 8 = true := by decide +kernel
private theorem p19_9 : Two.layer book19 job19 false 9 = true := by decide +kernel
private theorem p19_10 : Two.layer book19 job19 false 10 = true := by decide +kernel
private theorem p19_11 : Two.layer book19 job19 false 11 = true := by decide +kernel
private theorem p19_12 : Two.layer book19 job19 false 12 = true := by decide +kernel
private theorem p19_13 : Two.layer book19 job19 false 13 = true := by decide +kernel
private theorem p19_14 : Two.layer book19 job19 false 14 = true := by decide +kernel
private theorem p19_15 : Two.layer book19 job19 false 15 = true := by decide +kernel
private theorem p19_16 : Two.layer book19 job19 false 16 = true := by decide +kernel
private theorem p19_17 : Two.layer book19 job19 false 17 = true := by decide +kernel
private theorem p19_18 : Two.layer book19 job19 false 18 = true := by decide +kernel
private theorem p19_19 : Two.layer book19 job19 false 19 = true := by decide +kernel
private theorem p19_20 : Two.layer book19 job19 false 20 = true := by decide +kernel

theorem scan19 : Two.Scan book19 job19 false :=
  ⟨p19_0,p19_1,p19_2,p19_3,p19_4,p19_5,p19_6,p19_7,p19_8,p19_9,p19_10,p19_11,p19_12,p19_13,p19_14,p19_15,p19_16,p19_17,p19_18,p19_19,p19_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan19
