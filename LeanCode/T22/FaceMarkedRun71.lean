import T22.FaceWideTight
import T22.FaceMarkedData71

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs71 : book71.rates.valid witness71.q job71.mesh job71.rule := by decide +kernel
private theorem p71_0 : Band.Tight.layer book71 job71 allowance71 0 = true := by decide +kernel
private theorem p71_1 : Band.Tight.layer book71 job71 allowance71 1 = true := by decide +kernel
private theorem p71_2 : Band.Tight.layer book71 job71 allowance71 2 = true := by decide +kernel
private theorem p71_3 : Band.Tight.layer book71 job71 allowance71 3 = true := by decide +kernel
private theorem p71_4 : Band.Tight.layer book71 job71 allowance71 4 = true := by decide +kernel
private theorem p71_5 : Band.Tight.layer book71 job71 allowance71 5 = true := by decide +kernel
private theorem p71_6 : Band.Tight.layer book71 job71 allowance71 6 = true := by decide +kernel
private theorem p71_7 : Band.Tight.layer book71 job71 allowance71 7 = true := by decide +kernel
private theorem p71_8 : Band.Tight.layer book71 job71 allowance71 8 = true := by decide +kernel
private theorem p71_9 : Band.Tight.layer book71 job71 allowance71 9 = true := by decide +kernel
private theorem p71_10 : Band.Tight.layer book71 job71 allowance71 10 = true := by decide +kernel
private theorem p71_11 : Band.Tight.layer book71 job71 allowance71 11 = true := by decide +kernel
private theorem p71_12 : Band.Tight.layer book71 job71 allowance71 12 = true := by decide +kernel
private theorem p71_13 : Band.Tight.layer book71 job71 allowance71 13 = true := by decide +kernel
private theorem p71_14 : Band.Tight.layer book71 job71 allowance71 14 = true := by decide +kernel
private theorem p71_15 : Band.Tight.layer book71 job71 allowance71 15 = true := by decide +kernel
private theorem p71_16 : Band.Tight.layer book71 job71 allowance71 16 = true := by decide +kernel
private theorem p71_17 : Band.Tight.layer book71 job71 allowance71 17 = true := by decide +kernel
private theorem p71_18 : Band.Tight.layer book71 job71 allowance71 18 = true := by decide +kernel
private theorem p71_19 : Band.Tight.layer book71 job71 allowance71 19 = true := by decide +kernel
private theorem p71_20 : Band.Tight.layer book71 job71 allowance71 20 = true := by decide +kernel

theorem scan71 : Band.Tight.Scan book71 job71 allowance71 :=
  ⟨p71_0,p71_1,p71_2,p71_3,p71_4,p71_5,p71_6,p71_7,p71_8,p71_9,p71_10,p71_11,p71_12,p71_13,p71_14,p71_15,p71_16,p71_17,p71_18,p71_19,p71_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan71
