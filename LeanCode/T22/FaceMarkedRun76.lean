import T22.FaceWideTight
import T22.FaceMarkedData76

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs76 : book76.rates.valid witness76.q job76.mesh job76.rule := by decide +kernel
private theorem p76_0 : Band.Tight.layer book76 job76 allowance76 0 = true := by decide +kernel
private theorem p76_1 : Band.Tight.layer book76 job76 allowance76 1 = true := by decide +kernel
private theorem p76_2 : Band.Tight.layer book76 job76 allowance76 2 = true := by decide +kernel
private theorem p76_3 : Band.Tight.layer book76 job76 allowance76 3 = true := by decide +kernel
private theorem p76_4 : Band.Tight.layer book76 job76 allowance76 4 = true := by decide +kernel
private theorem p76_5 : Band.Tight.layer book76 job76 allowance76 5 = true := by decide +kernel
private theorem p76_6 : Band.Tight.layer book76 job76 allowance76 6 = true := by decide +kernel
private theorem p76_7 : Band.Tight.layer book76 job76 allowance76 7 = true := by decide +kernel
private theorem p76_8 : Band.Tight.layer book76 job76 allowance76 8 = true := by decide +kernel
private theorem p76_9 : Band.Tight.layer book76 job76 allowance76 9 = true := by decide +kernel
private theorem p76_10 : Band.Tight.layer book76 job76 allowance76 10 = true := by decide +kernel
private theorem p76_11 : Band.Tight.layer book76 job76 allowance76 11 = true := by decide +kernel
private theorem p76_12 : Band.Tight.layer book76 job76 allowance76 12 = true := by decide +kernel
private theorem p76_13 : Band.Tight.layer book76 job76 allowance76 13 = true := by decide +kernel
private theorem p76_14 : Band.Tight.layer book76 job76 allowance76 14 = true := by decide +kernel
private theorem p76_15 : Band.Tight.layer book76 job76 allowance76 15 = true := by decide +kernel
private theorem p76_16 : Band.Tight.layer book76 job76 allowance76 16 = true := by decide +kernel
private theorem p76_17 : Band.Tight.layer book76 job76 allowance76 17 = true := by decide +kernel
private theorem p76_18 : Band.Tight.layer book76 job76 allowance76 18 = true := by decide +kernel
private theorem p76_19 : Band.Tight.layer book76 job76 allowance76 19 = true := by decide +kernel
private theorem p76_20 : Band.Tight.layer book76 job76 allowance76 20 = true := by decide +kernel

theorem scan76 : Band.Tight.Scan book76 job76 allowance76 :=
  ⟨p76_0,p76_1,p76_2,p76_3,p76_4,p76_5,p76_6,p76_7,p76_8,p76_9,p76_10,p76_11,p76_12,p76_13,p76_14,p76_15,p76_16,p76_17,p76_18,p76_19,p76_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan76
