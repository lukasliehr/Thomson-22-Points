import T22.FaceWideTight
import T22.FaceMarkedData51

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs51 : book51.rates.valid witness51.q job51.mesh job51.rule := by decide +kernel
private theorem p51_0 : Band.Tight.layer book51 job51 allowance51 0 = true := by decide +kernel
private theorem p51_1 : Band.Tight.layer book51 job51 allowance51 1 = true := by decide +kernel
private theorem p51_2 : Band.Tight.layer book51 job51 allowance51 2 = true := by decide +kernel
private theorem p51_3 : Band.Tight.layer book51 job51 allowance51 3 = true := by decide +kernel
private theorem p51_4 : Band.Tight.layer book51 job51 allowance51 4 = true := by decide +kernel
private theorem p51_5 : Band.Tight.layer book51 job51 allowance51 5 = true := by decide +kernel
private theorem p51_6 : Band.Tight.layer book51 job51 allowance51 6 = true := by decide +kernel
private theorem p51_7 : Band.Tight.layer book51 job51 allowance51 7 = true := by decide +kernel
private theorem p51_8 : Band.Tight.layer book51 job51 allowance51 8 = true := by decide +kernel
private theorem p51_9 : Band.Tight.layer book51 job51 allowance51 9 = true := by decide +kernel
private theorem p51_10 : Band.Tight.layer book51 job51 allowance51 10 = true := by decide +kernel
private theorem p51_11 : Band.Tight.layer book51 job51 allowance51 11 = true := by decide +kernel
private theorem p51_12 : Band.Tight.layer book51 job51 allowance51 12 = true := by decide +kernel
private theorem p51_13 : Band.Tight.layer book51 job51 allowance51 13 = true := by decide +kernel
private theorem p51_14 : Band.Tight.layer book51 job51 allowance51 14 = true := by decide +kernel
private theorem p51_15 : Band.Tight.layer book51 job51 allowance51 15 = true := by decide +kernel
private theorem p51_16 : Band.Tight.layer book51 job51 allowance51 16 = true := by decide +kernel
private theorem p51_17 : Band.Tight.layer book51 job51 allowance51 17 = true := by decide +kernel
private theorem p51_18 : Band.Tight.layer book51 job51 allowance51 18 = true := by decide +kernel
private theorem p51_19 : Band.Tight.layer book51 job51 allowance51 19 = true := by decide +kernel
private theorem p51_20 : Band.Tight.layer book51 job51 allowance51 20 = true := by decide +kernel

theorem scan51 : Band.Tight.Scan book51 job51 allowance51 :=
  ⟨p51_0,p51_1,p51_2,p51_3,p51_4,p51_5,p51_6,p51_7,p51_8,p51_9,p51_10,p51_11,p51_12,p51_13,p51_14,p51_15,p51_16,p51_17,p51_18,p51_19,p51_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan51
