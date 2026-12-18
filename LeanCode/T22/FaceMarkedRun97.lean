import T22.FaceWideTight
import T22.FaceMarkedData97

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs97 : book97.rates.valid witness97.q job97.mesh job97.rule := by decide +kernel
private theorem p97_0 : Band.Tight.layer book97 job97 allowance97 0 = true := by decide +kernel
private theorem p97_1 : Band.Tight.layer book97 job97 allowance97 1 = true := by decide +kernel
private theorem p97_2 : Band.Tight.layer book97 job97 allowance97 2 = true := by decide +kernel
private theorem p97_3 : Band.Tight.layer book97 job97 allowance97 3 = true := by decide +kernel
private theorem p97_4 : Band.Tight.layer book97 job97 allowance97 4 = true := by decide +kernel
private theorem p97_5 : Band.Tight.layer book97 job97 allowance97 5 = true := by decide +kernel
private theorem p97_6 : Band.Tight.layer book97 job97 allowance97 6 = true := by decide +kernel
private theorem p97_7 : Band.Tight.layer book97 job97 allowance97 7 = true := by decide +kernel
private theorem p97_8 : Band.Tight.layer book97 job97 allowance97 8 = true := by decide +kernel
private theorem p97_9 : Band.Tight.layer book97 job97 allowance97 9 = true := by decide +kernel
private theorem p97_10 : Band.Tight.layer book97 job97 allowance97 10 = true := by decide +kernel
private theorem p97_11 : Band.Tight.layer book97 job97 allowance97 11 = true := by decide +kernel
private theorem p97_12 : Band.Tight.layer book97 job97 allowance97 12 = true := by decide +kernel
private theorem p97_13 : Band.Tight.layer book97 job97 allowance97 13 = true := by decide +kernel
private theorem p97_14 : Band.Tight.layer book97 job97 allowance97 14 = true := by decide +kernel
private theorem p97_15 : Band.Tight.layer book97 job97 allowance97 15 = true := by decide +kernel
private theorem p97_16 : Band.Tight.layer book97 job97 allowance97 16 = true := by decide +kernel
private theorem p97_17 : Band.Tight.layer book97 job97 allowance97 17 = true := by decide +kernel
private theorem p97_18 : Band.Tight.layer book97 job97 allowance97 18 = true := by decide +kernel
private theorem p97_19 : Band.Tight.layer book97 job97 allowance97 19 = true := by decide +kernel
private theorem p97_20 : Band.Tight.layer book97 job97 allowance97 20 = true := by decide +kernel

theorem scan97 : Band.Tight.Scan book97 job97 allowance97 :=
  ⟨p97_0,p97_1,p97_2,p97_3,p97_4,p97_5,p97_6,p97_7,p97_8,p97_9,p97_10,p97_11,p97_12,p97_13,p97_14,p97_15,p97_16,p97_17,p97_18,p97_19,p97_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan97
