import T22.FaceWideTight
import T22.FaceMarkedData68

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs68 : book68.rates.valid witness68.q job68.mesh job68.rule := by decide +kernel
private theorem p68_0 : Band.Tight.layer book68 job68 allowance68 0 = true := by decide +kernel
private theorem p68_1 : Band.Tight.layer book68 job68 allowance68 1 = true := by decide +kernel
private theorem p68_2 : Band.Tight.layer book68 job68 allowance68 2 = true := by decide +kernel
private theorem p68_3 : Band.Tight.layer book68 job68 allowance68 3 = true := by decide +kernel
private theorem p68_4 : Band.Tight.layer book68 job68 allowance68 4 = true := by decide +kernel
private theorem p68_5 : Band.Tight.layer book68 job68 allowance68 5 = true := by decide +kernel
private theorem p68_6 : Band.Tight.layer book68 job68 allowance68 6 = true := by decide +kernel
private theorem p68_7 : Band.Tight.layer book68 job68 allowance68 7 = true := by decide +kernel
private theorem p68_8 : Band.Tight.layer book68 job68 allowance68 8 = true := by decide +kernel
private theorem p68_9 : Band.Tight.layer book68 job68 allowance68 9 = true := by decide +kernel
private theorem p68_10 : Band.Tight.layer book68 job68 allowance68 10 = true := by decide +kernel
private theorem p68_11 : Band.Tight.layer book68 job68 allowance68 11 = true := by decide +kernel
private theorem p68_12 : Band.Tight.layer book68 job68 allowance68 12 = true := by decide +kernel
private theorem p68_13 : Band.Tight.layer book68 job68 allowance68 13 = true := by decide +kernel
private theorem p68_14 : Band.Tight.layer book68 job68 allowance68 14 = true := by decide +kernel
private theorem p68_15 : Band.Tight.layer book68 job68 allowance68 15 = true := by decide +kernel
private theorem p68_16 : Band.Tight.layer book68 job68 allowance68 16 = true := by decide +kernel
private theorem p68_17 : Band.Tight.layer book68 job68 allowance68 17 = true := by decide +kernel
private theorem p68_18 : Band.Tight.layer book68 job68 allowance68 18 = true := by decide +kernel
private theorem p68_19 : Band.Tight.layer book68 job68 allowance68 19 = true := by decide +kernel
private theorem p68_20 : Band.Tight.layer book68 job68 allowance68 20 = true := by decide +kernel

theorem scan68 : Band.Tight.Scan book68 job68 allowance68 :=
  ⟨p68_0,p68_1,p68_2,p68_3,p68_4,p68_5,p68_6,p68_7,p68_8,p68_9,p68_10,p68_11,p68_12,p68_13,p68_14,p68_15,p68_16,p68_17,p68_18,p68_19,p68_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan68
