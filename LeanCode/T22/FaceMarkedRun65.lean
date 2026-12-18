import T22.FaceWideTight
import T22.FaceMarkedData65

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs65 : book65.rates.valid witness65.q job65.mesh job65.rule := by decide +kernel
private theorem p65_0 : Band.Tight.layer book65 job65 allowance65 0 = true := by decide +kernel
private theorem p65_1 : Band.Tight.layer book65 job65 allowance65 1 = true := by decide +kernel
private theorem p65_2 : Band.Tight.layer book65 job65 allowance65 2 = true := by decide +kernel
private theorem p65_3 : Band.Tight.layer book65 job65 allowance65 3 = true := by decide +kernel
private theorem p65_4 : Band.Tight.layer book65 job65 allowance65 4 = true := by decide +kernel
private theorem p65_5 : Band.Tight.layer book65 job65 allowance65 5 = true := by decide +kernel
private theorem p65_6 : Band.Tight.layer book65 job65 allowance65 6 = true := by decide +kernel
private theorem p65_7 : Band.Tight.layer book65 job65 allowance65 7 = true := by decide +kernel
private theorem p65_8 : Band.Tight.layer book65 job65 allowance65 8 = true := by decide +kernel
private theorem p65_9 : Band.Tight.layer book65 job65 allowance65 9 = true := by decide +kernel
private theorem p65_10 : Band.Tight.layer book65 job65 allowance65 10 = true := by decide +kernel
private theorem p65_11 : Band.Tight.layer book65 job65 allowance65 11 = true := by decide +kernel
private theorem p65_12 : Band.Tight.layer book65 job65 allowance65 12 = true := by decide +kernel
private theorem p65_13 : Band.Tight.layer book65 job65 allowance65 13 = true := by decide +kernel
private theorem p65_14 : Band.Tight.layer book65 job65 allowance65 14 = true := by decide +kernel
private theorem p65_15 : Band.Tight.layer book65 job65 allowance65 15 = true := by decide +kernel
private theorem p65_16 : Band.Tight.layer book65 job65 allowance65 16 = true := by decide +kernel
private theorem p65_17 : Band.Tight.layer book65 job65 allowance65 17 = true := by decide +kernel
private theorem p65_18 : Band.Tight.layer book65 job65 allowance65 18 = true := by decide +kernel
private theorem p65_19 : Band.Tight.layer book65 job65 allowance65 19 = true := by decide +kernel
private theorem p65_20 : Band.Tight.layer book65 job65 allowance65 20 = true := by decide +kernel

theorem scan65 : Band.Tight.Scan book65 job65 allowance65 :=
  ⟨p65_0,p65_1,p65_2,p65_3,p65_4,p65_5,p65_6,p65_7,p65_8,p65_9,p65_10,p65_11,p65_12,p65_13,p65_14,p65_15,p65_16,p65_17,p65_18,p65_19,p65_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan65
