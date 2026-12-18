import T22.FaceWideTight
import T22.FaceMarkedData101

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs101 : book101.rates.valid witness101.q job101.mesh job101.rule := by decide +kernel
private theorem p101_0 : Band.Tight.layer book101 job101 allowance101 0 = true := by decide +kernel
private theorem p101_1 : Band.Tight.layer book101 job101 allowance101 1 = true := by decide +kernel
private theorem p101_2 : Band.Tight.layer book101 job101 allowance101 2 = true := by decide +kernel
private theorem p101_3 : Band.Tight.layer book101 job101 allowance101 3 = true := by decide +kernel
private theorem p101_4 : Band.Tight.layer book101 job101 allowance101 4 = true := by decide +kernel
private theorem p101_5 : Band.Tight.layer book101 job101 allowance101 5 = true := by decide +kernel
private theorem p101_6 : Band.Tight.layer book101 job101 allowance101 6 = true := by decide +kernel
private theorem p101_7 : Band.Tight.layer book101 job101 allowance101 7 = true := by decide +kernel
private theorem p101_8 : Band.Tight.layer book101 job101 allowance101 8 = true := by decide +kernel
private theorem p101_9 : Band.Tight.layer book101 job101 allowance101 9 = true := by decide +kernel
private theorem p101_10 : Band.Tight.layer book101 job101 allowance101 10 = true := by decide +kernel
private theorem p101_11 : Band.Tight.layer book101 job101 allowance101 11 = true := by decide +kernel
private theorem p101_12 : Band.Tight.layer book101 job101 allowance101 12 = true := by decide +kernel
private theorem p101_13 : Band.Tight.layer book101 job101 allowance101 13 = true := by decide +kernel
private theorem p101_14 : Band.Tight.layer book101 job101 allowance101 14 = true := by decide +kernel
private theorem p101_15 : Band.Tight.layer book101 job101 allowance101 15 = true := by decide +kernel
private theorem p101_16 : Band.Tight.layer book101 job101 allowance101 16 = true := by decide +kernel
private theorem p101_17 : Band.Tight.layer book101 job101 allowance101 17 = true := by decide +kernel
private theorem p101_18 : Band.Tight.layer book101 job101 allowance101 18 = true := by decide +kernel
private theorem p101_19 : Band.Tight.layer book101 job101 allowance101 19 = true := by decide +kernel
private theorem p101_20 : Band.Tight.layer book101 job101 allowance101 20 = true := by decide +kernel

theorem scan101 : Band.Tight.Scan book101 job101 allowance101 :=
  ⟨p101_0,p101_1,p101_2,p101_3,p101_4,p101_5,p101_6,p101_7,p101_8,p101_9,p101_10,p101_11,p101_12,p101_13,p101_14,p101_15,p101_16,p101_17,p101_18,p101_19,p101_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan101
