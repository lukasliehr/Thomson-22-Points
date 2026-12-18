import T22.FaceWideTight
import T22.FaceMarkedData109

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs109 : book109.rates.valid witness109.q job109.mesh job109.rule := by decide +kernel
private theorem p109_0 : Band.Tight.layer book109 job109 allowance109 0 = true := by decide +kernel
private theorem p109_1 : Band.Tight.layer book109 job109 allowance109 1 = true := by decide +kernel
private theorem p109_2 : Band.Tight.layer book109 job109 allowance109 2 = true := by decide +kernel
private theorem p109_3 : Band.Tight.layer book109 job109 allowance109 3 = true := by decide +kernel
private theorem p109_4 : Band.Tight.layer book109 job109 allowance109 4 = true := by decide +kernel
private theorem p109_5 : Band.Tight.layer book109 job109 allowance109 5 = true := by decide +kernel
private theorem p109_6 : Band.Tight.layer book109 job109 allowance109 6 = true := by decide +kernel
private theorem p109_7 : Band.Tight.layer book109 job109 allowance109 7 = true := by decide +kernel
private theorem p109_8 : Band.Tight.layer book109 job109 allowance109 8 = true := by decide +kernel
private theorem p109_9 : Band.Tight.layer book109 job109 allowance109 9 = true := by decide +kernel
private theorem p109_10 : Band.Tight.layer book109 job109 allowance109 10 = true := by decide +kernel
private theorem p109_11 : Band.Tight.layer book109 job109 allowance109 11 = true := by decide +kernel
private theorem p109_12 : Band.Tight.layer book109 job109 allowance109 12 = true := by decide +kernel
private theorem p109_13 : Band.Tight.layer book109 job109 allowance109 13 = true := by decide +kernel
private theorem p109_14 : Band.Tight.layer book109 job109 allowance109 14 = true := by decide +kernel
private theorem p109_15 : Band.Tight.layer book109 job109 allowance109 15 = true := by decide +kernel
private theorem p109_16 : Band.Tight.layer book109 job109 allowance109 16 = true := by decide +kernel
private theorem p109_17 : Band.Tight.layer book109 job109 allowance109 17 = true := by decide +kernel
private theorem p109_18 : Band.Tight.layer book109 job109 allowance109 18 = true := by decide +kernel
private theorem p109_19 : Band.Tight.layer book109 job109 allowance109 19 = true := by decide +kernel
private theorem p109_20 : Band.Tight.layer book109 job109 allowance109 20 = true := by decide +kernel

theorem scan109 : Band.Tight.Scan book109 job109 allowance109 :=
  ⟨p109_0,p109_1,p109_2,p109_3,p109_4,p109_5,p109_6,p109_7,p109_8,p109_9,p109_10,p109_11,p109_12,p109_13,p109_14,p109_15,p109_16,p109_17,p109_18,p109_19,p109_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan109
