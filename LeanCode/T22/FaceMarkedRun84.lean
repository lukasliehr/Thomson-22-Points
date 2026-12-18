import T22.FaceWideTight
import T22.FaceMarkedData84

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs84 : book84.rates.valid witness84.q job84.mesh job84.rule := by decide +kernel
private theorem p84_0 : Band.Tight.layer book84 job84 allowance84 0 = true := by decide +kernel
private theorem p84_1 : Band.Tight.layer book84 job84 allowance84 1 = true := by decide +kernel
private theorem p84_2 : Band.Tight.layer book84 job84 allowance84 2 = true := by decide +kernel
private theorem p84_3 : Band.Tight.layer book84 job84 allowance84 3 = true := by decide +kernel
private theorem p84_4 : Band.Tight.layer book84 job84 allowance84 4 = true := by decide +kernel
private theorem p84_5 : Band.Tight.layer book84 job84 allowance84 5 = true := by decide +kernel
private theorem p84_6 : Band.Tight.layer book84 job84 allowance84 6 = true := by decide +kernel
private theorem p84_7 : Band.Tight.layer book84 job84 allowance84 7 = true := by decide +kernel
private theorem p84_8 : Band.Tight.layer book84 job84 allowance84 8 = true := by decide +kernel
private theorem p84_9 : Band.Tight.layer book84 job84 allowance84 9 = true := by decide +kernel
private theorem p84_10 : Band.Tight.layer book84 job84 allowance84 10 = true := by decide +kernel
private theorem p84_11 : Band.Tight.layer book84 job84 allowance84 11 = true := by decide +kernel
private theorem p84_12 : Band.Tight.layer book84 job84 allowance84 12 = true := by decide +kernel
private theorem p84_13 : Band.Tight.layer book84 job84 allowance84 13 = true := by decide +kernel
private theorem p84_14 : Band.Tight.layer book84 job84 allowance84 14 = true := by decide +kernel
private theorem p84_15 : Band.Tight.layer book84 job84 allowance84 15 = true := by decide +kernel
private theorem p84_16 : Band.Tight.layer book84 job84 allowance84 16 = true := by decide +kernel
private theorem p84_17 : Band.Tight.layer book84 job84 allowance84 17 = true := by decide +kernel
private theorem p84_18 : Band.Tight.layer book84 job84 allowance84 18 = true := by decide +kernel
private theorem p84_19 : Band.Tight.layer book84 job84 allowance84 19 = true := by decide +kernel
private theorem p84_20 : Band.Tight.layer book84 job84 allowance84 20 = true := by decide +kernel

theorem scan84 : Band.Tight.Scan book84 job84 allowance84 :=
  ⟨p84_0,p84_1,p84_2,p84_3,p84_4,p84_5,p84_6,p84_7,p84_8,p84_9,p84_10,p84_11,p84_12,p84_13,p84_14,p84_15,p84_16,p84_17,p84_18,p84_19,p84_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan84
