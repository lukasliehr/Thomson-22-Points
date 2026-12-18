import T22.FaceMarkedOdd
import T22.FaceMarkedData86

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs86 : book86.rates.valid witness86.q job86.mesh job86.rule := by decide +kernel
private theorem p86_0 : Two.layer book86 job86 false 0 = true := by decide +kernel
private theorem p86_1 : Two.layer book86 job86 false 1 = true := by decide +kernel
private theorem p86_2 : Two.layer book86 job86 false 2 = true := by decide +kernel
private theorem p86_3 : Two.layer book86 job86 false 3 = true := by decide +kernel
private theorem p86_4 : Two.layer book86 job86 false 4 = true := by decide +kernel
private theorem p86_5 : Two.layer book86 job86 false 5 = true := by decide +kernel
private theorem p86_6 : Two.layer book86 job86 false 6 = true := by decide +kernel
private theorem p86_7 : Two.layer book86 job86 false 7 = true := by decide +kernel
private theorem p86_8 : Two.layer book86 job86 false 8 = true := by decide +kernel
private theorem p86_9 : Two.layer book86 job86 false 9 = true := by decide +kernel
private theorem p86_10 : Two.layer book86 job86 false 10 = true := by decide +kernel
private theorem p86_11 : Two.layer book86 job86 false 11 = true := by decide +kernel
private theorem p86_12 : Two.layer book86 job86 false 12 = true := by decide +kernel
private theorem p86_13 : Two.layer book86 job86 false 13 = true := by decide +kernel
private theorem p86_14 : Two.layer book86 job86 false 14 = true := by decide +kernel
private theorem p86_15 : Two.layer book86 job86 false 15 = true := by decide +kernel
private theorem p86_16 : Two.layer book86 job86 false 16 = true := by decide +kernel
private theorem p86_17 : Two.layer book86 job86 false 17 = true := by decide +kernel
private theorem p86_18 : Two.layer book86 job86 false 18 = true := by decide +kernel
private theorem p86_19 : Two.layer book86 job86 false 19 = true := by decide +kernel
private theorem p86_20 : Two.layer book86 job86 false 20 = true := by decide +kernel

theorem scan86 : Two.Scan book86 job86 false :=
  ⟨p86_0,p86_1,p86_2,p86_3,p86_4,p86_5,p86_6,p86_7,p86_8,p86_9,p86_10,p86_11,p86_12,p86_13,p86_14,p86_15,p86_16,p86_17,p86_18,p86_19,p86_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan86
