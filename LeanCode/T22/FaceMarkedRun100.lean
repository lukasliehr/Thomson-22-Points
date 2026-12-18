import T22.FaceWideTight
import T22.FaceMarkedData100

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs100 : book100.rates.valid witness100.q job100.mesh job100.rule := by decide +kernel
private theorem p100_0 : Band.Tight.layer book100 job100 allowance100 0 = true := by decide +kernel
private theorem p100_1 : Band.Tight.layer book100 job100 allowance100 1 = true := by decide +kernel
private theorem p100_2 : Band.Tight.layer book100 job100 allowance100 2 = true := by decide +kernel
private theorem p100_3 : Band.Tight.layer book100 job100 allowance100 3 = true := by decide +kernel
private theorem p100_4 : Band.Tight.layer book100 job100 allowance100 4 = true := by decide +kernel
private theorem p100_5 : Band.Tight.layer book100 job100 allowance100 5 = true := by decide +kernel
private theorem p100_6 : Band.Tight.layer book100 job100 allowance100 6 = true := by decide +kernel
private theorem p100_7 : Band.Tight.layer book100 job100 allowance100 7 = true := by decide +kernel
private theorem p100_8 : Band.Tight.layer book100 job100 allowance100 8 = true := by decide +kernel
private theorem p100_9 : Band.Tight.layer book100 job100 allowance100 9 = true := by decide +kernel
private theorem p100_10 : Band.Tight.layer book100 job100 allowance100 10 = true := by decide +kernel
private theorem p100_11 : Band.Tight.layer book100 job100 allowance100 11 = true := by decide +kernel
private theorem p100_12 : Band.Tight.layer book100 job100 allowance100 12 = true := by decide +kernel
private theorem p100_13 : Band.Tight.layer book100 job100 allowance100 13 = true := by decide +kernel
private theorem p100_14 : Band.Tight.layer book100 job100 allowance100 14 = true := by decide +kernel
private theorem p100_15 : Band.Tight.layer book100 job100 allowance100 15 = true := by decide +kernel
private theorem p100_16 : Band.Tight.layer book100 job100 allowance100 16 = true := by decide +kernel
private theorem p100_17 : Band.Tight.layer book100 job100 allowance100 17 = true := by decide +kernel
private theorem p100_18 : Band.Tight.layer book100 job100 allowance100 18 = true := by decide +kernel
private theorem p100_19 : Band.Tight.layer book100 job100 allowance100 19 = true := by decide +kernel
private theorem p100_20 : Band.Tight.layer book100 job100 allowance100 20 = true := by decide +kernel

theorem scan100 : Band.Tight.Scan book100 job100 allowance100 :=
  ⟨p100_0,p100_1,p100_2,p100_3,p100_4,p100_5,p100_6,p100_7,p100_8,p100_9,p100_10,p100_11,p100_12,p100_13,p100_14,p100_15,p100_16,p100_17,p100_18,p100_19,p100_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan100
