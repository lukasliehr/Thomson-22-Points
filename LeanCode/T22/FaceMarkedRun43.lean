import T22.FaceMarkedOdd
import T22.FaceMarkedData43

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs43 : book43.rates.valid witness43.q job43.mesh job43.rule := by decide +kernel
private theorem p43_0 : Two.layer book43 job43 false 0 = true := by decide +kernel
private theorem p43_1 : Two.layer book43 job43 false 1 = true := by decide +kernel
private theorem p43_2 : Two.layer book43 job43 false 2 = true := by decide +kernel
private theorem p43_3 : Two.layer book43 job43 false 3 = true := by decide +kernel
private theorem p43_4 : Two.layer book43 job43 false 4 = true := by decide +kernel
private theorem p43_5 : Two.layer book43 job43 false 5 = true := by decide +kernel
private theorem p43_6 : Two.layer book43 job43 false 6 = true := by decide +kernel
private theorem p43_7 : Two.layer book43 job43 false 7 = true := by decide +kernel
private theorem p43_8 : Two.layer book43 job43 false 8 = true := by decide +kernel
private theorem p43_9 : Two.layer book43 job43 false 9 = true := by decide +kernel
private theorem p43_10 : Two.layer book43 job43 false 10 = true := by decide +kernel
private theorem p43_11 : Two.layer book43 job43 false 11 = true := by decide +kernel
private theorem p43_12 : Two.layer book43 job43 false 12 = true := by decide +kernel
private theorem p43_13 : Two.layer book43 job43 false 13 = true := by decide +kernel
private theorem p43_14 : Two.layer book43 job43 false 14 = true := by decide +kernel
private theorem p43_15 : Two.layer book43 job43 false 15 = true := by decide +kernel
private theorem p43_16 : Two.layer book43 job43 false 16 = true := by decide +kernel
private theorem p43_17 : Two.layer book43 job43 false 17 = true := by decide +kernel
private theorem p43_18 : Two.layer book43 job43 false 18 = true := by decide +kernel
private theorem p43_19 : Two.layer book43 job43 false 19 = true := by decide +kernel
private theorem p43_20 : Two.layer book43 job43 false 20 = true := by decide +kernel

theorem scan43 : Two.Scan book43 job43 false :=
  ⟨p43_0,p43_1,p43_2,p43_3,p43_4,p43_5,p43_6,p43_7,p43_8,p43_9,p43_10,p43_11,p43_12,p43_13,p43_14,p43_15,p43_16,p43_17,p43_18,p43_19,p43_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan43
