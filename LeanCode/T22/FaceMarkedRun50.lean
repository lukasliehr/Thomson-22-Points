import T22.FaceWideTight
import T22.FaceMarkedData50

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs50 : book50.rates.valid witness50.q job50.mesh job50.rule := by decide +kernel
private theorem p50_0 : Band.Tight.layer book50 job50 allowance50 0 = true := by decide +kernel
private theorem p50_1 : Band.Tight.layer book50 job50 allowance50 1 = true := by decide +kernel
private theorem p50_2 : Band.Tight.layer book50 job50 allowance50 2 = true := by decide +kernel
private theorem p50_3 : Band.Tight.layer book50 job50 allowance50 3 = true := by decide +kernel
private theorem p50_4 : Band.Tight.layer book50 job50 allowance50 4 = true := by decide +kernel
private theorem p50_5 : Band.Tight.layer book50 job50 allowance50 5 = true := by decide +kernel
private theorem p50_6 : Band.Tight.layer book50 job50 allowance50 6 = true := by decide +kernel
private theorem p50_7 : Band.Tight.layer book50 job50 allowance50 7 = true := by decide +kernel
private theorem p50_8 : Band.Tight.layer book50 job50 allowance50 8 = true := by decide +kernel
private theorem p50_9 : Band.Tight.layer book50 job50 allowance50 9 = true := by decide +kernel
private theorem p50_10 : Band.Tight.layer book50 job50 allowance50 10 = true := by decide +kernel
private theorem p50_11 : Band.Tight.layer book50 job50 allowance50 11 = true := by decide +kernel
private theorem p50_12 : Band.Tight.layer book50 job50 allowance50 12 = true := by decide +kernel
private theorem p50_13 : Band.Tight.layer book50 job50 allowance50 13 = true := by decide +kernel
private theorem p50_14 : Band.Tight.layer book50 job50 allowance50 14 = true := by decide +kernel
private theorem p50_15 : Band.Tight.layer book50 job50 allowance50 15 = true := by decide +kernel
private theorem p50_16 : Band.Tight.layer book50 job50 allowance50 16 = true := by decide +kernel
private theorem p50_17 : Band.Tight.layer book50 job50 allowance50 17 = true := by decide +kernel
private theorem p50_18 : Band.Tight.layer book50 job50 allowance50 18 = true := by decide +kernel
private theorem p50_19 : Band.Tight.layer book50 job50 allowance50 19 = true := by decide +kernel
private theorem p50_20 : Band.Tight.layer book50 job50 allowance50 20 = true := by decide +kernel

theorem scan50 : Band.Tight.Scan book50 job50 allowance50 :=
  ⟨p50_0,p50_1,p50_2,p50_3,p50_4,p50_5,p50_6,p50_7,p50_8,p50_9,p50_10,p50_11,p50_12,p50_13,p50_14,p50_15,p50_16,p50_17,p50_18,p50_19,p50_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan50
