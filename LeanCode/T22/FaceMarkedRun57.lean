import T22.FaceWideTight
import T22.FaceMarkedData57

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs57 : book57.rates.valid witness57.q job57.mesh job57.rule := by decide +kernel
private theorem p57_0 : Band.Tight.layer book57 job57 allowance57 0 = true := by decide +kernel
private theorem p57_1 : Band.Tight.layer book57 job57 allowance57 1 = true := by decide +kernel
private theorem p57_2 : Band.Tight.layer book57 job57 allowance57 2 = true := by decide +kernel
private theorem p57_3 : Band.Tight.layer book57 job57 allowance57 3 = true := by decide +kernel
private theorem p57_4 : Band.Tight.layer book57 job57 allowance57 4 = true := by decide +kernel
private theorem p57_5 : Band.Tight.layer book57 job57 allowance57 5 = true := by decide +kernel
private theorem p57_6 : Band.Tight.layer book57 job57 allowance57 6 = true := by decide +kernel
private theorem p57_7 : Band.Tight.layer book57 job57 allowance57 7 = true := by decide +kernel
private theorem p57_8 : Band.Tight.layer book57 job57 allowance57 8 = true := by decide +kernel
private theorem p57_9 : Band.Tight.layer book57 job57 allowance57 9 = true := by decide +kernel
private theorem p57_10 : Band.Tight.layer book57 job57 allowance57 10 = true := by decide +kernel
private theorem p57_11 : Band.Tight.layer book57 job57 allowance57 11 = true := by decide +kernel
private theorem p57_12 : Band.Tight.layer book57 job57 allowance57 12 = true := by decide +kernel
private theorem p57_13 : Band.Tight.layer book57 job57 allowance57 13 = true := by decide +kernel
private theorem p57_14 : Band.Tight.layer book57 job57 allowance57 14 = true := by decide +kernel
private theorem p57_15 : Band.Tight.layer book57 job57 allowance57 15 = true := by decide +kernel
private theorem p57_16 : Band.Tight.layer book57 job57 allowance57 16 = true := by decide +kernel
private theorem p57_17 : Band.Tight.layer book57 job57 allowance57 17 = true := by decide +kernel
private theorem p57_18 : Band.Tight.layer book57 job57 allowance57 18 = true := by decide +kernel
private theorem p57_19 : Band.Tight.layer book57 job57 allowance57 19 = true := by decide +kernel
private theorem p57_20 : Band.Tight.layer book57 job57 allowance57 20 = true := by decide +kernel

theorem scan57 : Band.Tight.Scan book57 job57 allowance57 :=
  ⟨p57_0,p57_1,p57_2,p57_3,p57_4,p57_5,p57_6,p57_7,p57_8,p57_9,p57_10,p57_11,p57_12,p57_13,p57_14,p57_15,p57_16,p57_17,p57_18,p57_19,p57_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan57
