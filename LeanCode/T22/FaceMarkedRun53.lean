import T22.FaceWideTight
import T22.FaceMarkedData53

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs53 : book53.rates.valid witness53.q job53.mesh job53.rule := by decide +kernel
private theorem p53_0 : Band.Tight.layer book53 job53 allowance53 0 = true := by decide +kernel
private theorem p53_1 : Band.Tight.layer book53 job53 allowance53 1 = true := by decide +kernel
private theorem p53_2 : Band.Tight.layer book53 job53 allowance53 2 = true := by decide +kernel
private theorem p53_3 : Band.Tight.layer book53 job53 allowance53 3 = true := by decide +kernel
private theorem p53_4 : Band.Tight.layer book53 job53 allowance53 4 = true := by decide +kernel
private theorem p53_5 : Band.Tight.layer book53 job53 allowance53 5 = true := by decide +kernel
private theorem p53_6 : Band.Tight.layer book53 job53 allowance53 6 = true := by decide +kernel
private theorem p53_7 : Band.Tight.layer book53 job53 allowance53 7 = true := by decide +kernel
private theorem p53_8 : Band.Tight.layer book53 job53 allowance53 8 = true := by decide +kernel
private theorem p53_9 : Band.Tight.layer book53 job53 allowance53 9 = true := by decide +kernel
private theorem p53_10 : Band.Tight.layer book53 job53 allowance53 10 = true := by decide +kernel
private theorem p53_11 : Band.Tight.layer book53 job53 allowance53 11 = true := by decide +kernel
private theorem p53_12 : Band.Tight.layer book53 job53 allowance53 12 = true := by decide +kernel
private theorem p53_13 : Band.Tight.layer book53 job53 allowance53 13 = true := by decide +kernel
private theorem p53_14 : Band.Tight.layer book53 job53 allowance53 14 = true := by decide +kernel
private theorem p53_15 : Band.Tight.layer book53 job53 allowance53 15 = true := by decide +kernel
private theorem p53_16 : Band.Tight.layer book53 job53 allowance53 16 = true := by decide +kernel
private theorem p53_17 : Band.Tight.layer book53 job53 allowance53 17 = true := by decide +kernel
private theorem p53_18 : Band.Tight.layer book53 job53 allowance53 18 = true := by decide +kernel
private theorem p53_19 : Band.Tight.layer book53 job53 allowance53 19 = true := by decide +kernel
private theorem p53_20 : Band.Tight.layer book53 job53 allowance53 20 = true := by decide +kernel

theorem scan53 : Band.Tight.Scan book53 job53 allowance53 :=
  ⟨p53_0,p53_1,p53_2,p53_3,p53_4,p53_5,p53_6,p53_7,p53_8,p53_9,p53_10,p53_11,p53_12,p53_13,p53_14,p53_15,p53_16,p53_17,p53_18,p53_19,p53_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan53
