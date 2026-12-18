import T22.FaceWideTight
import T22.FaceMarkedData74

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs74 : book74.rates.valid witness74.q job74.mesh job74.rule := by decide +kernel
private theorem p74_0 : Band.Tight.layer book74 job74 allowance74 0 = true := by decide +kernel
private theorem p74_1 : Band.Tight.layer book74 job74 allowance74 1 = true := by decide +kernel
private theorem p74_2 : Band.Tight.layer book74 job74 allowance74 2 = true := by decide +kernel
private theorem p74_3 : Band.Tight.layer book74 job74 allowance74 3 = true := by decide +kernel
private theorem p74_4 : Band.Tight.layer book74 job74 allowance74 4 = true := by decide +kernel
private theorem p74_5 : Band.Tight.layer book74 job74 allowance74 5 = true := by decide +kernel
private theorem p74_6 : Band.Tight.layer book74 job74 allowance74 6 = true := by decide +kernel
private theorem p74_7 : Band.Tight.layer book74 job74 allowance74 7 = true := by decide +kernel
private theorem p74_8 : Band.Tight.layer book74 job74 allowance74 8 = true := by decide +kernel
private theorem p74_9 : Band.Tight.layer book74 job74 allowance74 9 = true := by decide +kernel
private theorem p74_10 : Band.Tight.layer book74 job74 allowance74 10 = true := by decide +kernel
private theorem p74_11 : Band.Tight.layer book74 job74 allowance74 11 = true := by decide +kernel
private theorem p74_12 : Band.Tight.layer book74 job74 allowance74 12 = true := by decide +kernel
private theorem p74_13 : Band.Tight.layer book74 job74 allowance74 13 = true := by decide +kernel
private theorem p74_14 : Band.Tight.layer book74 job74 allowance74 14 = true := by decide +kernel
private theorem p74_15 : Band.Tight.layer book74 job74 allowance74 15 = true := by decide +kernel
private theorem p74_16 : Band.Tight.layer book74 job74 allowance74 16 = true := by decide +kernel
private theorem p74_17 : Band.Tight.layer book74 job74 allowance74 17 = true := by decide +kernel
private theorem p74_18 : Band.Tight.layer book74 job74 allowance74 18 = true := by decide +kernel
private theorem p74_19 : Band.Tight.layer book74 job74 allowance74 19 = true := by decide +kernel
private theorem p74_20 : Band.Tight.layer book74 job74 allowance74 20 = true := by decide +kernel

theorem scan74 : Band.Tight.Scan book74 job74 allowance74 :=
  ⟨p74_0,p74_1,p74_2,p74_3,p74_4,p74_5,p74_6,p74_7,p74_8,p74_9,p74_10,p74_11,p74_12,p74_13,p74_14,p74_15,p74_16,p74_17,p74_18,p74_19,p74_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan74
