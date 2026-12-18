import T22.FaceWideTight
import T22.FaceMarkedData85

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs85 : book85.rates.valid witness85.q job85.mesh job85.rule := by decide +kernel
private theorem p85_0 : Band.Tight.layer book85 job85 allowance85 0 = true := by decide +kernel
private theorem p85_1 : Band.Tight.layer book85 job85 allowance85 1 = true := by decide +kernel
private theorem p85_2 : Band.Tight.layer book85 job85 allowance85 2 = true := by decide +kernel
private theorem p85_3 : Band.Tight.layer book85 job85 allowance85 3 = true := by decide +kernel
private theorem p85_4 : Band.Tight.layer book85 job85 allowance85 4 = true := by decide +kernel
private theorem p85_5 : Band.Tight.layer book85 job85 allowance85 5 = true := by decide +kernel
private theorem p85_6 : Band.Tight.layer book85 job85 allowance85 6 = true := by decide +kernel
private theorem p85_7 : Band.Tight.layer book85 job85 allowance85 7 = true := by decide +kernel
private theorem p85_8 : Band.Tight.layer book85 job85 allowance85 8 = true := by decide +kernel
private theorem p85_9 : Band.Tight.layer book85 job85 allowance85 9 = true := by decide +kernel
private theorem p85_10 : Band.Tight.layer book85 job85 allowance85 10 = true := by decide +kernel
private theorem p85_11 : Band.Tight.layer book85 job85 allowance85 11 = true := by decide +kernel
private theorem p85_12 : Band.Tight.layer book85 job85 allowance85 12 = true := by decide +kernel
private theorem p85_13 : Band.Tight.layer book85 job85 allowance85 13 = true := by decide +kernel
private theorem p85_14 : Band.Tight.layer book85 job85 allowance85 14 = true := by decide +kernel
private theorem p85_15 : Band.Tight.layer book85 job85 allowance85 15 = true := by decide +kernel
private theorem p85_16 : Band.Tight.layer book85 job85 allowance85 16 = true := by decide +kernel
private theorem p85_17 : Band.Tight.layer book85 job85 allowance85 17 = true := by decide +kernel
private theorem p85_18 : Band.Tight.layer book85 job85 allowance85 18 = true := by decide +kernel
private theorem p85_19 : Band.Tight.layer book85 job85 allowance85 19 = true := by decide +kernel
private theorem p85_20 : Band.Tight.layer book85 job85 allowance85 20 = true := by decide +kernel

theorem scan85 : Band.Tight.Scan book85 job85 allowance85 :=
  ⟨p85_0,p85_1,p85_2,p85_3,p85_4,p85_5,p85_6,p85_7,p85_8,p85_9,p85_10,p85_11,p85_12,p85_13,p85_14,p85_15,p85_16,p85_17,p85_18,p85_19,p85_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan85
