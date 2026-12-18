import T22.FaceWideTight
import T22.FaceMarkedData106

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs106 : book106.rates.valid witness106.q job106.mesh job106.rule := by decide +kernel
private theorem p106_0 : Band.Tight.layer book106 job106 allowance106 0 = true := by decide +kernel
private theorem p106_1 : Band.Tight.layer book106 job106 allowance106 1 = true := by decide +kernel
private theorem p106_2 : Band.Tight.layer book106 job106 allowance106 2 = true := by decide +kernel
private theorem p106_3 : Band.Tight.layer book106 job106 allowance106 3 = true := by decide +kernel
private theorem p106_4 : Band.Tight.layer book106 job106 allowance106 4 = true := by decide +kernel
private theorem p106_5 : Band.Tight.layer book106 job106 allowance106 5 = true := by decide +kernel
private theorem p106_6 : Band.Tight.layer book106 job106 allowance106 6 = true := by decide +kernel
private theorem p106_7 : Band.Tight.layer book106 job106 allowance106 7 = true := by decide +kernel
private theorem p106_8 : Band.Tight.layer book106 job106 allowance106 8 = true := by decide +kernel
private theorem p106_9 : Band.Tight.layer book106 job106 allowance106 9 = true := by decide +kernel
private theorem p106_10 : Band.Tight.layer book106 job106 allowance106 10 = true := by decide +kernel
private theorem p106_11 : Band.Tight.layer book106 job106 allowance106 11 = true := by decide +kernel
private theorem p106_12 : Band.Tight.layer book106 job106 allowance106 12 = true := by decide +kernel
private theorem p106_13 : Band.Tight.layer book106 job106 allowance106 13 = true := by decide +kernel
private theorem p106_14 : Band.Tight.layer book106 job106 allowance106 14 = true := by decide +kernel
private theorem p106_15 : Band.Tight.layer book106 job106 allowance106 15 = true := by decide +kernel
private theorem p106_16 : Band.Tight.layer book106 job106 allowance106 16 = true := by decide +kernel
private theorem p106_17 : Band.Tight.layer book106 job106 allowance106 17 = true := by decide +kernel
private theorem p106_18 : Band.Tight.layer book106 job106 allowance106 18 = true := by decide +kernel
private theorem p106_19 : Band.Tight.layer book106 job106 allowance106 19 = true := by decide +kernel
private theorem p106_20 : Band.Tight.layer book106 job106 allowance106 20 = true := by decide +kernel

theorem scan106 : Band.Tight.Scan book106 job106 allowance106 :=
  ⟨p106_0,p106_1,p106_2,p106_3,p106_4,p106_5,p106_6,p106_7,p106_8,p106_9,p106_10,p106_11,p106_12,p106_13,p106_14,p106_15,p106_16,p106_17,p106_18,p106_19,p106_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan106
