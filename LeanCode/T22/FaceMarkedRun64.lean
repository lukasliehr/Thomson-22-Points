import T22.FaceWideTight
import T22.FaceMarkedData64

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs64 : book64.rates.valid witness64.q job64.mesh job64.rule := by decide +kernel
private theorem p64_0 : Band.Tight.layer book64 job64 allowance64 0 = true := by decide +kernel
private theorem p64_1 : Band.Tight.layer book64 job64 allowance64 1 = true := by decide +kernel
private theorem p64_2 : Band.Tight.layer book64 job64 allowance64 2 = true := by decide +kernel
private theorem p64_3 : Band.Tight.layer book64 job64 allowance64 3 = true := by decide +kernel
private theorem p64_4 : Band.Tight.layer book64 job64 allowance64 4 = true := by decide +kernel
private theorem p64_5 : Band.Tight.layer book64 job64 allowance64 5 = true := by decide +kernel
private theorem p64_6 : Band.Tight.layer book64 job64 allowance64 6 = true := by decide +kernel
private theorem p64_7 : Band.Tight.layer book64 job64 allowance64 7 = true := by decide +kernel
private theorem p64_8 : Band.Tight.layer book64 job64 allowance64 8 = true := by decide +kernel
private theorem p64_9 : Band.Tight.layer book64 job64 allowance64 9 = true := by decide +kernel
private theorem p64_10 : Band.Tight.layer book64 job64 allowance64 10 = true := by decide +kernel
private theorem p64_11 : Band.Tight.layer book64 job64 allowance64 11 = true := by decide +kernel
private theorem p64_12 : Band.Tight.layer book64 job64 allowance64 12 = true := by decide +kernel
private theorem p64_13 : Band.Tight.layer book64 job64 allowance64 13 = true := by decide +kernel
private theorem p64_14 : Band.Tight.layer book64 job64 allowance64 14 = true := by decide +kernel
private theorem p64_15 : Band.Tight.layer book64 job64 allowance64 15 = true := by decide +kernel
private theorem p64_16 : Band.Tight.layer book64 job64 allowance64 16 = true := by decide +kernel
private theorem p64_17 : Band.Tight.layer book64 job64 allowance64 17 = true := by decide +kernel
private theorem p64_18 : Band.Tight.layer book64 job64 allowance64 18 = true := by decide +kernel
private theorem p64_19 : Band.Tight.layer book64 job64 allowance64 19 = true := by decide +kernel
private theorem p64_20 : Band.Tight.layer book64 job64 allowance64 20 = true := by decide +kernel

theorem scan64 : Band.Tight.Scan book64 job64 allowance64 :=
  ⟨p64_0,p64_1,p64_2,p64_3,p64_4,p64_5,p64_6,p64_7,p64_8,p64_9,p64_10,p64_11,p64_12,p64_13,p64_14,p64_15,p64_16,p64_17,p64_18,p64_19,p64_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan64
