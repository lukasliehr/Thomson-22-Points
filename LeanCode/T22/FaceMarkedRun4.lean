import T22.FaceMarkedSpeed
import T22.FaceMarkedData4

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs4 : book4.rates.valid witness4.q job4.mesh job4.rule := by decide +kernel
private theorem p4_0 : Swift.layer book4 job4 false 0 = true := by decide +kernel
private theorem p4_1 : Swift.layer book4 job4 false 1 = true := by decide +kernel
private theorem p4_2 : Swift.layer book4 job4 false 2 = true := by decide +kernel
private theorem p4_3 : Swift.layer book4 job4 false 3 = true := by decide +kernel
private theorem p4_4 : Swift.layer book4 job4 false 4 = true := by decide +kernel
private theorem p4_5 : Swift.layer book4 job4 false 5 = true := by decide +kernel
private theorem p4_6 : Swift.layer book4 job4 false 6 = true := by decide +kernel
private theorem p4_7 : Swift.layer book4 job4 false 7 = true := by decide +kernel
private theorem p4_8 : Swift.layer book4 job4 false 8 = true := by decide +kernel
private theorem p4_9 : Swift.layer book4 job4 false 9 = true := by decide +kernel
private theorem p4_10 : Swift.layer book4 job4 false 10 = true := by decide +kernel
private theorem p4_11 : Swift.layer book4 job4 false 11 = true := by decide +kernel
private theorem p4_12 : Swift.layer book4 job4 false 12 = true := by decide +kernel
private theorem p4_13 : Swift.layer book4 job4 false 13 = true := by decide +kernel
private theorem p4_14 : Swift.layer book4 job4 false 14 = true := by decide +kernel
private theorem p4_15 : Swift.layer book4 job4 false 15 = true := by decide +kernel
private theorem p4_16 : Swift.layer book4 job4 false 16 = true := by decide +kernel
private theorem p4_17 : Swift.layer book4 job4 false 17 = true := by decide +kernel
private theorem p4_18 : Swift.layer book4 job4 false 18 = true := by decide +kernel
private theorem p4_19 : Swift.layer book4 job4 false 19 = true := by decide +kernel
private theorem p4_20 : Swift.layer book4 job4 false 20 = true := by decide +kernel

theorem scan4 : Swift.Scan book4 job4 false :=
  ⟨p4_0,p4_1,p4_2,p4_3,p4_4,p4_5,p4_6,p4_7,p4_8,p4_9,p4_10,p4_11,p4_12,p4_13,p4_14,p4_15,p4_16,p4_17,p4_18,p4_19,p4_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan4
