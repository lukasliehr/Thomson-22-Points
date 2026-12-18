import T22.FaceWideTight
import T22.FaceMarkedData107

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs107 : book107.rates.valid witness107.q job107.mesh job107.rule := by decide +kernel
private theorem p107_0 : Band.Tight.layer book107 job107 allowance107 0 = true := by decide +kernel
private theorem p107_1 : Band.Tight.layer book107 job107 allowance107 1 = true := by decide +kernel
private theorem p107_2 : Band.Tight.layer book107 job107 allowance107 2 = true := by decide +kernel
private theorem p107_3 : Band.Tight.layer book107 job107 allowance107 3 = true := by decide +kernel
private theorem p107_4 : Band.Tight.layer book107 job107 allowance107 4 = true := by decide +kernel
private theorem p107_5 : Band.Tight.layer book107 job107 allowance107 5 = true := by decide +kernel
private theorem p107_6 : Band.Tight.layer book107 job107 allowance107 6 = true := by decide +kernel
private theorem p107_7 : Band.Tight.layer book107 job107 allowance107 7 = true := by decide +kernel
private theorem p107_8 : Band.Tight.layer book107 job107 allowance107 8 = true := by decide +kernel
private theorem p107_9 : Band.Tight.layer book107 job107 allowance107 9 = true := by decide +kernel
private theorem p107_10 : Band.Tight.layer book107 job107 allowance107 10 = true := by decide +kernel
private theorem p107_11 : Band.Tight.layer book107 job107 allowance107 11 = true := by decide +kernel
private theorem p107_12 : Band.Tight.layer book107 job107 allowance107 12 = true := by decide +kernel
private theorem p107_13 : Band.Tight.layer book107 job107 allowance107 13 = true := by decide +kernel
private theorem p107_14 : Band.Tight.layer book107 job107 allowance107 14 = true := by decide +kernel
private theorem p107_15 : Band.Tight.layer book107 job107 allowance107 15 = true := by decide +kernel
private theorem p107_16 : Band.Tight.layer book107 job107 allowance107 16 = true := by decide +kernel
private theorem p107_17 : Band.Tight.layer book107 job107 allowance107 17 = true := by decide +kernel
private theorem p107_18 : Band.Tight.layer book107 job107 allowance107 18 = true := by decide +kernel
private theorem p107_19 : Band.Tight.layer book107 job107 allowance107 19 = true := by decide +kernel
private theorem p107_20 : Band.Tight.layer book107 job107 allowance107 20 = true := by decide +kernel

theorem scan107 : Band.Tight.Scan book107 job107 allowance107 :=
  ⟨p107_0,p107_1,p107_2,p107_3,p107_4,p107_5,p107_6,p107_7,p107_8,p107_9,p107_10,p107_11,p107_12,p107_13,p107_14,p107_15,p107_16,p107_17,p107_18,p107_19,p107_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan107
