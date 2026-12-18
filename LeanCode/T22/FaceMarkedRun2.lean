import T22.FaceWideTight
import T22.FaceMarkedData2

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs2 : book2.rates.valid witness2.q job2.mesh job2.rule := by decide +kernel
private theorem p2_0 : Band.Tight.layer book2 job2 allowance2 0 = true := by decide +kernel
private theorem p2_1 : Band.Tight.layer book2 job2 allowance2 1 = true := by decide +kernel
private theorem p2_2 : Band.Tight.layer book2 job2 allowance2 2 = true := by decide +kernel
private theorem p2_3 : Band.Tight.layer book2 job2 allowance2 3 = true := by decide +kernel
private theorem p2_4 : Band.Tight.layer book2 job2 allowance2 4 = true := by decide +kernel
private theorem p2_5 : Band.Tight.layer book2 job2 allowance2 5 = true := by decide +kernel
private theorem p2_6 : Band.Tight.layer book2 job2 allowance2 6 = true := by decide +kernel
private theorem p2_7 : Band.Tight.layer book2 job2 allowance2 7 = true := by decide +kernel
private theorem p2_8 : Band.Tight.layer book2 job2 allowance2 8 = true := by decide +kernel
private theorem p2_9 : Band.Tight.layer book2 job2 allowance2 9 = true := by decide +kernel
private theorem p2_10 : Band.Tight.layer book2 job2 allowance2 10 = true := by decide +kernel
private theorem p2_11 : Band.Tight.layer book2 job2 allowance2 11 = true := by decide +kernel
private theorem p2_12 : Band.Tight.layer book2 job2 allowance2 12 = true := by decide +kernel
private theorem p2_13 : Band.Tight.layer book2 job2 allowance2 13 = true := by decide +kernel
private theorem p2_14 : Band.Tight.layer book2 job2 allowance2 14 = true := by decide +kernel
private theorem p2_15 : Band.Tight.layer book2 job2 allowance2 15 = true := by decide +kernel
private theorem p2_16 : Band.Tight.layer book2 job2 allowance2 16 = true := by decide +kernel
private theorem p2_17 : Band.Tight.layer book2 job2 allowance2 17 = true := by decide +kernel
private theorem p2_18 : Band.Tight.layer book2 job2 allowance2 18 = true := by decide +kernel
private theorem p2_19 : Band.Tight.layer book2 job2 allowance2 19 = true := by decide +kernel
private theorem p2_20 : Band.Tight.layer book2 job2 allowance2 20 = true := by decide +kernel

theorem scan2 : Band.Tight.Scan book2 job2 allowance2 :=
  ⟨p2_0,p2_1,p2_2,p2_3,p2_4,p2_5,p2_6,p2_7,p2_8,p2_9,p2_10,p2_11,p2_12,p2_13,p2_14,p2_15,p2_16,p2_17,p2_18,p2_19,p2_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan2
