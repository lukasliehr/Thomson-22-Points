import T22.FaceWideTight
import T22.FaceMarkedData104

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs104 : book104.rates.valid witness104.q job104.mesh job104.rule := by decide +kernel
private theorem p104_0 : Band.Tight.layer book104 job104 allowance104 0 = true := by decide +kernel
private theorem p104_1 : Band.Tight.layer book104 job104 allowance104 1 = true := by decide +kernel
private theorem p104_2 : Band.Tight.layer book104 job104 allowance104 2 = true := by decide +kernel
private theorem p104_3 : Band.Tight.layer book104 job104 allowance104 3 = true := by decide +kernel
private theorem p104_4 : Band.Tight.layer book104 job104 allowance104 4 = true := by decide +kernel
private theorem p104_5 : Band.Tight.layer book104 job104 allowance104 5 = true := by decide +kernel
private theorem p104_6 : Band.Tight.layer book104 job104 allowance104 6 = true := by decide +kernel
private theorem p104_7 : Band.Tight.layer book104 job104 allowance104 7 = true := by decide +kernel
private theorem p104_8 : Band.Tight.layer book104 job104 allowance104 8 = true := by decide +kernel
private theorem p104_9 : Band.Tight.layer book104 job104 allowance104 9 = true := by decide +kernel
private theorem p104_10 : Band.Tight.layer book104 job104 allowance104 10 = true := by decide +kernel
private theorem p104_11 : Band.Tight.layer book104 job104 allowance104 11 = true := by decide +kernel
private theorem p104_12 : Band.Tight.layer book104 job104 allowance104 12 = true := by decide +kernel
private theorem p104_13 : Band.Tight.layer book104 job104 allowance104 13 = true := by decide +kernel
private theorem p104_14 : Band.Tight.layer book104 job104 allowance104 14 = true := by decide +kernel
private theorem p104_15 : Band.Tight.layer book104 job104 allowance104 15 = true := by decide +kernel
private theorem p104_16 : Band.Tight.layer book104 job104 allowance104 16 = true := by decide +kernel
private theorem p104_17 : Band.Tight.layer book104 job104 allowance104 17 = true := by decide +kernel
private theorem p104_18 : Band.Tight.layer book104 job104 allowance104 18 = true := by decide +kernel
private theorem p104_19 : Band.Tight.layer book104 job104 allowance104 19 = true := by decide +kernel
private theorem p104_20 : Band.Tight.layer book104 job104 allowance104 20 = true := by decide +kernel

theorem scan104 : Band.Tight.Scan book104 job104 allowance104 :=
  ⟨p104_0,p104_1,p104_2,p104_3,p104_4,p104_5,p104_6,p104_7,p104_8,p104_9,p104_10,p104_11,p104_12,p104_13,p104_14,p104_15,p104_16,p104_17,p104_18,p104_19,p104_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan104
