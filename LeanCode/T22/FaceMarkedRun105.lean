import T22.FaceWideTight
import T22.FaceMarkedData105

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs105 : book105.rates.valid witness105.q job105.mesh job105.rule := by decide +kernel
private theorem p105_0 : Band.Tight.layer book105 job105 allowance105 0 = true := by decide +kernel
private theorem p105_1 : Band.Tight.layer book105 job105 allowance105 1 = true := by decide +kernel
private theorem p105_2 : Band.Tight.layer book105 job105 allowance105 2 = true := by decide +kernel
private theorem p105_3 : Band.Tight.layer book105 job105 allowance105 3 = true := by decide +kernel
private theorem p105_4 : Band.Tight.layer book105 job105 allowance105 4 = true := by decide +kernel
private theorem p105_5 : Band.Tight.layer book105 job105 allowance105 5 = true := by decide +kernel
private theorem p105_6 : Band.Tight.layer book105 job105 allowance105 6 = true := by decide +kernel
private theorem p105_7 : Band.Tight.layer book105 job105 allowance105 7 = true := by decide +kernel
private theorem p105_8 : Band.Tight.layer book105 job105 allowance105 8 = true := by decide +kernel
private theorem p105_9 : Band.Tight.layer book105 job105 allowance105 9 = true := by decide +kernel
private theorem p105_10 : Band.Tight.layer book105 job105 allowance105 10 = true := by decide +kernel
private theorem p105_11 : Band.Tight.layer book105 job105 allowance105 11 = true := by decide +kernel
private theorem p105_12 : Band.Tight.layer book105 job105 allowance105 12 = true := by decide +kernel
private theorem p105_13 : Band.Tight.layer book105 job105 allowance105 13 = true := by decide +kernel
private theorem p105_14 : Band.Tight.layer book105 job105 allowance105 14 = true := by decide +kernel
private theorem p105_15 : Band.Tight.layer book105 job105 allowance105 15 = true := by decide +kernel
private theorem p105_16 : Band.Tight.layer book105 job105 allowance105 16 = true := by decide +kernel
private theorem p105_17 : Band.Tight.layer book105 job105 allowance105 17 = true := by decide +kernel
private theorem p105_18 : Band.Tight.layer book105 job105 allowance105 18 = true := by decide +kernel
private theorem p105_19 : Band.Tight.layer book105 job105 allowance105 19 = true := by decide +kernel
private theorem p105_20 : Band.Tight.layer book105 job105 allowance105 20 = true := by decide +kernel

theorem scan105 : Band.Tight.Scan book105 job105 allowance105 :=
  ⟨p105_0,p105_1,p105_2,p105_3,p105_4,p105_5,p105_6,p105_7,p105_8,p105_9,p105_10,p105_11,p105_12,p105_13,p105_14,p105_15,p105_16,p105_17,p105_18,p105_19,p105_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan105
