import T22.FaceWideTight
import T22.FaceMarkedData70

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs70 : book70.rates.valid witness70.q job70.mesh job70.rule := by decide +kernel
private theorem p70_0 : Band.Tight.layer book70 job70 allowance70 0 = true := by decide +kernel
private theorem p70_1 : Band.Tight.layer book70 job70 allowance70 1 = true := by decide +kernel
private theorem p70_2 : Band.Tight.layer book70 job70 allowance70 2 = true := by decide +kernel
private theorem p70_3 : Band.Tight.layer book70 job70 allowance70 3 = true := by decide +kernel
private theorem p70_4 : Band.Tight.layer book70 job70 allowance70 4 = true := by decide +kernel
private theorem p70_5 : Band.Tight.layer book70 job70 allowance70 5 = true := by decide +kernel
private theorem p70_6 : Band.Tight.layer book70 job70 allowance70 6 = true := by decide +kernel
private theorem p70_7 : Band.Tight.layer book70 job70 allowance70 7 = true := by decide +kernel
private theorem p70_8 : Band.Tight.layer book70 job70 allowance70 8 = true := by decide +kernel
private theorem p70_9 : Band.Tight.layer book70 job70 allowance70 9 = true := by decide +kernel
private theorem p70_10 : Band.Tight.layer book70 job70 allowance70 10 = true := by decide +kernel
private theorem p70_11 : Band.Tight.layer book70 job70 allowance70 11 = true := by decide +kernel
private theorem p70_12 : Band.Tight.layer book70 job70 allowance70 12 = true := by decide +kernel
private theorem p70_13 : Band.Tight.layer book70 job70 allowance70 13 = true := by decide +kernel
private theorem p70_14 : Band.Tight.layer book70 job70 allowance70 14 = true := by decide +kernel
private theorem p70_15 : Band.Tight.layer book70 job70 allowance70 15 = true := by decide +kernel
private theorem p70_16 : Band.Tight.layer book70 job70 allowance70 16 = true := by decide +kernel
private theorem p70_17 : Band.Tight.layer book70 job70 allowance70 17 = true := by decide +kernel
private theorem p70_18 : Band.Tight.layer book70 job70 allowance70 18 = true := by decide +kernel
private theorem p70_19 : Band.Tight.layer book70 job70 allowance70 19 = true := by decide +kernel
private theorem p70_20 : Band.Tight.layer book70 job70 allowance70 20 = true := by decide +kernel

theorem scan70 : Band.Tight.Scan book70 job70 allowance70 :=
  ⟨p70_0,p70_1,p70_2,p70_3,p70_4,p70_5,p70_6,p70_7,p70_8,p70_9,p70_10,p70_11,p70_12,p70_13,p70_14,p70_15,p70_16,p70_17,p70_18,p70_19,p70_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan70
