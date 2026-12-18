import T22.FaceWideTight
import T22.FaceMarkedData103

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs103 : book103.rates.valid witness103.q job103.mesh job103.rule := by decide +kernel
private theorem p103_0 : Band.Tight.layer book103 job103 allowance103 0 = true := by decide +kernel
private theorem p103_1 : Band.Tight.layer book103 job103 allowance103 1 = true := by decide +kernel
private theorem p103_2 : Band.Tight.layer book103 job103 allowance103 2 = true := by decide +kernel
private theorem p103_3 : Band.Tight.layer book103 job103 allowance103 3 = true := by decide +kernel
private theorem p103_4 : Band.Tight.layer book103 job103 allowance103 4 = true := by decide +kernel
private theorem p103_5 : Band.Tight.layer book103 job103 allowance103 5 = true := by decide +kernel
private theorem p103_6 : Band.Tight.layer book103 job103 allowance103 6 = true := by decide +kernel
private theorem p103_7 : Band.Tight.layer book103 job103 allowance103 7 = true := by decide +kernel
private theorem p103_8 : Band.Tight.layer book103 job103 allowance103 8 = true := by decide +kernel
private theorem p103_9 : Band.Tight.layer book103 job103 allowance103 9 = true := by decide +kernel
private theorem p103_10 : Band.Tight.layer book103 job103 allowance103 10 = true := by decide +kernel
private theorem p103_11 : Band.Tight.layer book103 job103 allowance103 11 = true := by decide +kernel
private theorem p103_12 : Band.Tight.layer book103 job103 allowance103 12 = true := by decide +kernel
private theorem p103_13 : Band.Tight.layer book103 job103 allowance103 13 = true := by decide +kernel
private theorem p103_14 : Band.Tight.layer book103 job103 allowance103 14 = true := by decide +kernel
private theorem p103_15 : Band.Tight.layer book103 job103 allowance103 15 = true := by decide +kernel
private theorem p103_16 : Band.Tight.layer book103 job103 allowance103 16 = true := by decide +kernel
private theorem p103_17 : Band.Tight.layer book103 job103 allowance103 17 = true := by decide +kernel
private theorem p103_18 : Band.Tight.layer book103 job103 allowance103 18 = true := by decide +kernel
private theorem p103_19 : Band.Tight.layer book103 job103 allowance103 19 = true := by decide +kernel
private theorem p103_20 : Band.Tight.layer book103 job103 allowance103 20 = true := by decide +kernel

theorem scan103 : Band.Tight.Scan book103 job103 allowance103 :=
  ⟨p103_0,p103_1,p103_2,p103_3,p103_4,p103_5,p103_6,p103_7,p103_8,p103_9,p103_10,p103_11,p103_12,p103_13,p103_14,p103_15,p103_16,p103_17,p103_18,p103_19,p103_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan103
