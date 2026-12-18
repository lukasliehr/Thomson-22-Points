import T22.FaceWideTight
import T22.FaceMarkedData67

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs67 : book67.rates.valid witness67.q job67.mesh job67.rule := by decide +kernel
private theorem p67_0 : Band.Tight.layer book67 job67 allowance67 0 = true := by decide +kernel
private theorem p67_1 : Band.Tight.layer book67 job67 allowance67 1 = true := by decide +kernel
private theorem p67_2 : Band.Tight.layer book67 job67 allowance67 2 = true := by decide +kernel
private theorem p67_3 : Band.Tight.layer book67 job67 allowance67 3 = true := by decide +kernel
private theorem p67_4 : Band.Tight.layer book67 job67 allowance67 4 = true := by decide +kernel
private theorem p67_5 : Band.Tight.layer book67 job67 allowance67 5 = true := by decide +kernel
private theorem p67_6 : Band.Tight.layer book67 job67 allowance67 6 = true := by decide +kernel
private theorem p67_7 : Band.Tight.layer book67 job67 allowance67 7 = true := by decide +kernel
private theorem p67_8 : Band.Tight.layer book67 job67 allowance67 8 = true := by decide +kernel
private theorem p67_9 : Band.Tight.layer book67 job67 allowance67 9 = true := by decide +kernel
private theorem p67_10 : Band.Tight.layer book67 job67 allowance67 10 = true := by decide +kernel
private theorem p67_11 : Band.Tight.layer book67 job67 allowance67 11 = true := by decide +kernel
private theorem p67_12 : Band.Tight.layer book67 job67 allowance67 12 = true := by decide +kernel
private theorem p67_13 : Band.Tight.layer book67 job67 allowance67 13 = true := by decide +kernel
private theorem p67_14 : Band.Tight.layer book67 job67 allowance67 14 = true := by decide +kernel
private theorem p67_15 : Band.Tight.layer book67 job67 allowance67 15 = true := by decide +kernel
private theorem p67_16 : Band.Tight.layer book67 job67 allowance67 16 = true := by decide +kernel
private theorem p67_17 : Band.Tight.layer book67 job67 allowance67 17 = true := by decide +kernel
private theorem p67_18 : Band.Tight.layer book67 job67 allowance67 18 = true := by decide +kernel
private theorem p67_19 : Band.Tight.layer book67 job67 allowance67 19 = true := by decide +kernel
private theorem p67_20 : Band.Tight.layer book67 job67 allowance67 20 = true := by decide +kernel

theorem scan67 : Band.Tight.Scan book67 job67 allowance67 :=
  ⟨p67_0,p67_1,p67_2,p67_3,p67_4,p67_5,p67_6,p67_7,p67_8,p67_9,p67_10,p67_11,p67_12,p67_13,p67_14,p67_15,p67_16,p67_17,p67_18,p67_19,p67_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan67
