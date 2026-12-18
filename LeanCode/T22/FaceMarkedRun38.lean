import T22.FaceWideTight
import T22.FaceMarkedData38

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs38 : book38.rates.valid witness38.q job38.mesh job38.rule := by decide +kernel
private theorem p38_0 : Band.Tight.layer book38 job38 allowance38 0 = true := by decide +kernel
private theorem p38_1 : Band.Tight.layer book38 job38 allowance38 1 = true := by decide +kernel
private theorem p38_2 : Band.Tight.layer book38 job38 allowance38 2 = true := by decide +kernel
private theorem p38_3 : Band.Tight.layer book38 job38 allowance38 3 = true := by decide +kernel
private theorem p38_4 : Band.Tight.layer book38 job38 allowance38 4 = true := by decide +kernel
private theorem p38_5 : Band.Tight.layer book38 job38 allowance38 5 = true := by decide +kernel
private theorem p38_6 : Band.Tight.layer book38 job38 allowance38 6 = true := by decide +kernel
private theorem p38_7 : Band.Tight.layer book38 job38 allowance38 7 = true := by decide +kernel
private theorem p38_8 : Band.Tight.layer book38 job38 allowance38 8 = true := by decide +kernel
private theorem p38_9 : Band.Tight.layer book38 job38 allowance38 9 = true := by decide +kernel
private theorem p38_10 : Band.Tight.layer book38 job38 allowance38 10 = true := by decide +kernel
private theorem p38_11 : Band.Tight.layer book38 job38 allowance38 11 = true := by decide +kernel
private theorem p38_12 : Band.Tight.layer book38 job38 allowance38 12 = true := by decide +kernel
private theorem p38_13 : Band.Tight.layer book38 job38 allowance38 13 = true := by decide +kernel
private theorem p38_14 : Band.Tight.layer book38 job38 allowance38 14 = true := by decide +kernel
private theorem p38_15 : Band.Tight.layer book38 job38 allowance38 15 = true := by decide +kernel
private theorem p38_16 : Band.Tight.layer book38 job38 allowance38 16 = true := by decide +kernel
private theorem p38_17 : Band.Tight.layer book38 job38 allowance38 17 = true := by decide +kernel
private theorem p38_18 : Band.Tight.layer book38 job38 allowance38 18 = true := by decide +kernel
private theorem p38_19 : Band.Tight.layer book38 job38 allowance38 19 = true := by decide +kernel
private theorem p38_20 : Band.Tight.layer book38 job38 allowance38 20 = true := by decide +kernel

theorem scan38 : Band.Tight.Scan book38 job38 allowance38 :=
  ⟨p38_0,p38_1,p38_2,p38_3,p38_4,p38_5,p38_6,p38_7,p38_8,p38_9,p38_10,p38_11,p38_12,p38_13,p38_14,p38_15,p38_16,p38_17,p38_18,p38_19,p38_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan38
