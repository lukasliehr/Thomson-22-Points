import T22.FaceWideTight
import T22.FaceMarkedData75

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs75 : book75.rates.valid witness75.q job75.mesh job75.rule := by decide +kernel
private theorem p75_0 : Band.Tight.layer book75 job75 allowance75 0 = true := by decide +kernel
private theorem p75_1 : Band.Tight.layer book75 job75 allowance75 1 = true := by decide +kernel
private theorem p75_2 : Band.Tight.layer book75 job75 allowance75 2 = true := by decide +kernel
private theorem p75_3 : Band.Tight.layer book75 job75 allowance75 3 = true := by decide +kernel
private theorem p75_4 : Band.Tight.layer book75 job75 allowance75 4 = true := by decide +kernel
private theorem p75_5 : Band.Tight.layer book75 job75 allowance75 5 = true := by decide +kernel
private theorem p75_6 : Band.Tight.layer book75 job75 allowance75 6 = true := by decide +kernel
private theorem p75_7 : Band.Tight.layer book75 job75 allowance75 7 = true := by decide +kernel
private theorem p75_8 : Band.Tight.layer book75 job75 allowance75 8 = true := by decide +kernel
private theorem p75_9 : Band.Tight.layer book75 job75 allowance75 9 = true := by decide +kernel
private theorem p75_10 : Band.Tight.layer book75 job75 allowance75 10 = true := by decide +kernel
private theorem p75_11 : Band.Tight.layer book75 job75 allowance75 11 = true := by decide +kernel
private theorem p75_12 : Band.Tight.layer book75 job75 allowance75 12 = true := by decide +kernel
private theorem p75_13 : Band.Tight.layer book75 job75 allowance75 13 = true := by decide +kernel
private theorem p75_14 : Band.Tight.layer book75 job75 allowance75 14 = true := by decide +kernel
private theorem p75_15 : Band.Tight.layer book75 job75 allowance75 15 = true := by decide +kernel
private theorem p75_16 : Band.Tight.layer book75 job75 allowance75 16 = true := by decide +kernel
private theorem p75_17 : Band.Tight.layer book75 job75 allowance75 17 = true := by decide +kernel
private theorem p75_18 : Band.Tight.layer book75 job75 allowance75 18 = true := by decide +kernel
private theorem p75_19 : Band.Tight.layer book75 job75 allowance75 19 = true := by decide +kernel
private theorem p75_20 : Band.Tight.layer book75 job75 allowance75 20 = true := by decide +kernel

theorem scan75 : Band.Tight.Scan book75 job75 allowance75 :=
  ⟨p75_0,p75_1,p75_2,p75_3,p75_4,p75_5,p75_6,p75_7,p75_8,p75_9,p75_10,p75_11,p75_12,p75_13,p75_14,p75_15,p75_16,p75_17,p75_18,p75_19,p75_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan75
