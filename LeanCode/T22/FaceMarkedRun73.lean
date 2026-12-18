import T22.FaceWideTight
import T22.FaceMarkedData73

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs73 : book73.rates.valid witness73.q job73.mesh job73.rule := by decide +kernel
private theorem p73_0 : Band.Tight.layer book73 job73 allowance73 0 = true := by decide +kernel
private theorem p73_1 : Band.Tight.layer book73 job73 allowance73 1 = true := by decide +kernel
private theorem p73_2 : Band.Tight.layer book73 job73 allowance73 2 = true := by decide +kernel
private theorem p73_3 : Band.Tight.layer book73 job73 allowance73 3 = true := by decide +kernel
private theorem p73_4 : Band.Tight.layer book73 job73 allowance73 4 = true := by decide +kernel
private theorem p73_5 : Band.Tight.layer book73 job73 allowance73 5 = true := by decide +kernel
private theorem p73_6 : Band.Tight.layer book73 job73 allowance73 6 = true := by decide +kernel
private theorem p73_7 : Band.Tight.layer book73 job73 allowance73 7 = true := by decide +kernel
private theorem p73_8 : Band.Tight.layer book73 job73 allowance73 8 = true := by decide +kernel
private theorem p73_9 : Band.Tight.layer book73 job73 allowance73 9 = true := by decide +kernel
private theorem p73_10 : Band.Tight.layer book73 job73 allowance73 10 = true := by decide +kernel
private theorem p73_11 : Band.Tight.layer book73 job73 allowance73 11 = true := by decide +kernel
private theorem p73_12 : Band.Tight.layer book73 job73 allowance73 12 = true := by decide +kernel
private theorem p73_13 : Band.Tight.layer book73 job73 allowance73 13 = true := by decide +kernel
private theorem p73_14 : Band.Tight.layer book73 job73 allowance73 14 = true := by decide +kernel
private theorem p73_15 : Band.Tight.layer book73 job73 allowance73 15 = true := by decide +kernel
private theorem p73_16 : Band.Tight.layer book73 job73 allowance73 16 = true := by decide +kernel
private theorem p73_17 : Band.Tight.layer book73 job73 allowance73 17 = true := by decide +kernel
private theorem p73_18 : Band.Tight.layer book73 job73 allowance73 18 = true := by decide +kernel
private theorem p73_19 : Band.Tight.layer book73 job73 allowance73 19 = true := by decide +kernel
private theorem p73_20 : Band.Tight.layer book73 job73 allowance73 20 = true := by decide +kernel

theorem scan73 : Band.Tight.Scan book73 job73 allowance73 :=
  ⟨p73_0,p73_1,p73_2,p73_3,p73_4,p73_5,p73_6,p73_7,p73_8,p73_9,p73_10,p73_11,p73_12,p73_13,p73_14,p73_15,p73_16,p73_17,p73_18,p73_19,p73_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan73
