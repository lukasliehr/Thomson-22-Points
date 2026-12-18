import T22.FaceWideTight
import T22.FaceMarkedData59

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs59 : book59.rates.valid witness59.q job59.mesh job59.rule := by decide +kernel
private theorem p59_0 : Band.Tight.layer book59 job59 allowance59 0 = true := by decide +kernel
private theorem p59_1 : Band.Tight.layer book59 job59 allowance59 1 = true := by decide +kernel
private theorem p59_2 : Band.Tight.layer book59 job59 allowance59 2 = true := by decide +kernel
private theorem p59_3 : Band.Tight.layer book59 job59 allowance59 3 = true := by decide +kernel
private theorem p59_4 : Band.Tight.layer book59 job59 allowance59 4 = true := by decide +kernel
private theorem p59_5 : Band.Tight.layer book59 job59 allowance59 5 = true := by decide +kernel
private theorem p59_6 : Band.Tight.layer book59 job59 allowance59 6 = true := by decide +kernel
private theorem p59_7 : Band.Tight.layer book59 job59 allowance59 7 = true := by decide +kernel
private theorem p59_8 : Band.Tight.layer book59 job59 allowance59 8 = true := by decide +kernel
private theorem p59_9 : Band.Tight.layer book59 job59 allowance59 9 = true := by decide +kernel
private theorem p59_10 : Band.Tight.layer book59 job59 allowance59 10 = true := by decide +kernel
private theorem p59_11 : Band.Tight.layer book59 job59 allowance59 11 = true := by decide +kernel
private theorem p59_12 : Band.Tight.layer book59 job59 allowance59 12 = true := by decide +kernel
private theorem p59_13 : Band.Tight.layer book59 job59 allowance59 13 = true := by decide +kernel
private theorem p59_14 : Band.Tight.layer book59 job59 allowance59 14 = true := by decide +kernel
private theorem p59_15 : Band.Tight.layer book59 job59 allowance59 15 = true := by decide +kernel
private theorem p59_16 : Band.Tight.layer book59 job59 allowance59 16 = true := by decide +kernel
private theorem p59_17 : Band.Tight.layer book59 job59 allowance59 17 = true := by decide +kernel
private theorem p59_18 : Band.Tight.layer book59 job59 allowance59 18 = true := by decide +kernel
private theorem p59_19 : Band.Tight.layer book59 job59 allowance59 19 = true := by decide +kernel
private theorem p59_20 : Band.Tight.layer book59 job59 allowance59 20 = true := by decide +kernel

theorem scan59 : Band.Tight.Scan book59 job59 allowance59 :=
  ⟨p59_0,p59_1,p59_2,p59_3,p59_4,p59_5,p59_6,p59_7,p59_8,p59_9,p59_10,p59_11,p59_12,p59_13,p59_14,p59_15,p59_16,p59_17,p59_18,p59_19,p59_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan59
