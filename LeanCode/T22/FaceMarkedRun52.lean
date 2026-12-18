import T22.FaceWideTight
import T22.FaceMarkedData52

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs52 : book52.rates.valid witness52.q job52.mesh job52.rule := by decide +kernel
private theorem p52_0 : Band.Tight.layer book52 job52 allowance52 0 = true := by decide +kernel
private theorem p52_1 : Band.Tight.layer book52 job52 allowance52 1 = true := by decide +kernel
private theorem p52_2 : Band.Tight.layer book52 job52 allowance52 2 = true := by decide +kernel
private theorem p52_3 : Band.Tight.layer book52 job52 allowance52 3 = true := by decide +kernel
private theorem p52_4 : Band.Tight.layer book52 job52 allowance52 4 = true := by decide +kernel
private theorem p52_5 : Band.Tight.layer book52 job52 allowance52 5 = true := by decide +kernel
private theorem p52_6 : Band.Tight.layer book52 job52 allowance52 6 = true := by decide +kernel
private theorem p52_7 : Band.Tight.layer book52 job52 allowance52 7 = true := by decide +kernel
private theorem p52_8 : Band.Tight.layer book52 job52 allowance52 8 = true := by decide +kernel
private theorem p52_9 : Band.Tight.layer book52 job52 allowance52 9 = true := by decide +kernel
private theorem p52_10 : Band.Tight.layer book52 job52 allowance52 10 = true := by decide +kernel
private theorem p52_11 : Band.Tight.layer book52 job52 allowance52 11 = true := by decide +kernel
private theorem p52_12 : Band.Tight.layer book52 job52 allowance52 12 = true := by decide +kernel
private theorem p52_13 : Band.Tight.layer book52 job52 allowance52 13 = true := by decide +kernel
private theorem p52_14 : Band.Tight.layer book52 job52 allowance52 14 = true := by decide +kernel
private theorem p52_15 : Band.Tight.layer book52 job52 allowance52 15 = true := by decide +kernel
private theorem p52_16 : Band.Tight.layer book52 job52 allowance52 16 = true := by decide +kernel
private theorem p52_17 : Band.Tight.layer book52 job52 allowance52 17 = true := by decide +kernel
private theorem p52_18 : Band.Tight.layer book52 job52 allowance52 18 = true := by decide +kernel
private theorem p52_19 : Band.Tight.layer book52 job52 allowance52 19 = true := by decide +kernel
private theorem p52_20 : Band.Tight.layer book52 job52 allowance52 20 = true := by decide +kernel

theorem scan52 : Band.Tight.Scan book52 job52 allowance52 :=
  ⟨p52_0,p52_1,p52_2,p52_3,p52_4,p52_5,p52_6,p52_7,p52_8,p52_9,p52_10,p52_11,p52_12,p52_13,p52_14,p52_15,p52_16,p52_17,p52_18,p52_19,p52_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan52
