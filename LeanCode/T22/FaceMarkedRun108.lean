import T22.FaceWideTight
import T22.FaceMarkedData108

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs108 : book108.rates.valid witness108.q job108.mesh job108.rule := by decide +kernel
private theorem p108_0 : Band.Tight.layer book108 job108 allowance108 0 = true := by decide +kernel
private theorem p108_1 : Band.Tight.layer book108 job108 allowance108 1 = true := by decide +kernel
private theorem p108_2 : Band.Tight.layer book108 job108 allowance108 2 = true := by decide +kernel
private theorem p108_3 : Band.Tight.layer book108 job108 allowance108 3 = true := by decide +kernel
private theorem p108_4 : Band.Tight.layer book108 job108 allowance108 4 = true := by decide +kernel
private theorem p108_5 : Band.Tight.layer book108 job108 allowance108 5 = true := by decide +kernel
private theorem p108_6 : Band.Tight.layer book108 job108 allowance108 6 = true := by decide +kernel
private theorem p108_7 : Band.Tight.layer book108 job108 allowance108 7 = true := by decide +kernel
private theorem p108_8 : Band.Tight.layer book108 job108 allowance108 8 = true := by decide +kernel
private theorem p108_9 : Band.Tight.layer book108 job108 allowance108 9 = true := by decide +kernel
private theorem p108_10 : Band.Tight.layer book108 job108 allowance108 10 = true := by decide +kernel
private theorem p108_11 : Band.Tight.layer book108 job108 allowance108 11 = true := by decide +kernel
private theorem p108_12 : Band.Tight.layer book108 job108 allowance108 12 = true := by decide +kernel
private theorem p108_13 : Band.Tight.layer book108 job108 allowance108 13 = true := by decide +kernel
private theorem p108_14 : Band.Tight.layer book108 job108 allowance108 14 = true := by decide +kernel
private theorem p108_15 : Band.Tight.layer book108 job108 allowance108 15 = true := by decide +kernel
private theorem p108_16 : Band.Tight.layer book108 job108 allowance108 16 = true := by decide +kernel
private theorem p108_17 : Band.Tight.layer book108 job108 allowance108 17 = true := by decide +kernel
private theorem p108_18 : Band.Tight.layer book108 job108 allowance108 18 = true := by decide +kernel
private theorem p108_19 : Band.Tight.layer book108 job108 allowance108 19 = true := by decide +kernel
private theorem p108_20 : Band.Tight.layer book108 job108 allowance108 20 = true := by decide +kernel

theorem scan108 : Band.Tight.Scan book108 job108 allowance108 :=
  ⟨p108_0,p108_1,p108_2,p108_3,p108_4,p108_5,p108_6,p108_7,p108_8,p108_9,p108_10,p108_11,p108_12,p108_13,p108_14,p108_15,p108_16,p108_17,p108_18,p108_19,p108_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan108
