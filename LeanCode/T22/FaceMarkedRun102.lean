import T22.FaceWideTight
import T22.FaceMarkedData102

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs102 : book102.rates.valid witness102.q job102.mesh job102.rule := by decide +kernel
private theorem p102_0 : Band.Tight.layer book102 job102 allowance102 0 = true := by decide +kernel
private theorem p102_1 : Band.Tight.layer book102 job102 allowance102 1 = true := by decide +kernel
private theorem p102_2 : Band.Tight.layer book102 job102 allowance102 2 = true := by decide +kernel
private theorem p102_3 : Band.Tight.layer book102 job102 allowance102 3 = true := by decide +kernel
private theorem p102_4 : Band.Tight.layer book102 job102 allowance102 4 = true := by decide +kernel
private theorem p102_5 : Band.Tight.layer book102 job102 allowance102 5 = true := by decide +kernel
private theorem p102_6 : Band.Tight.layer book102 job102 allowance102 6 = true := by decide +kernel
private theorem p102_7 : Band.Tight.layer book102 job102 allowance102 7 = true := by decide +kernel
private theorem p102_8 : Band.Tight.layer book102 job102 allowance102 8 = true := by decide +kernel
private theorem p102_9 : Band.Tight.layer book102 job102 allowance102 9 = true := by decide +kernel
private theorem p102_10 : Band.Tight.layer book102 job102 allowance102 10 = true := by decide +kernel
private theorem p102_11 : Band.Tight.layer book102 job102 allowance102 11 = true := by decide +kernel
private theorem p102_12 : Band.Tight.layer book102 job102 allowance102 12 = true := by decide +kernel
private theorem p102_13 : Band.Tight.layer book102 job102 allowance102 13 = true := by decide +kernel
private theorem p102_14 : Band.Tight.layer book102 job102 allowance102 14 = true := by decide +kernel
private theorem p102_15 : Band.Tight.layer book102 job102 allowance102 15 = true := by decide +kernel
private theorem p102_16 : Band.Tight.layer book102 job102 allowance102 16 = true := by decide +kernel
private theorem p102_17 : Band.Tight.layer book102 job102 allowance102 17 = true := by decide +kernel
private theorem p102_18 : Band.Tight.layer book102 job102 allowance102 18 = true := by decide +kernel
private theorem p102_19 : Band.Tight.layer book102 job102 allowance102 19 = true := by decide +kernel
private theorem p102_20 : Band.Tight.layer book102 job102 allowance102 20 = true := by decide +kernel

theorem scan102 : Band.Tight.Scan book102 job102 allowance102 :=
  ⟨p102_0,p102_1,p102_2,p102_3,p102_4,p102_5,p102_6,p102_7,p102_8,p102_9,p102_10,p102_11,p102_12,p102_13,p102_14,p102_15,p102_16,p102_17,p102_18,p102_19,p102_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan102
