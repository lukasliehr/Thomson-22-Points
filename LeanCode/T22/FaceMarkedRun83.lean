import T22.FaceWideTight
import T22.FaceMarkedData83

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs83 : book83.rates.valid witness83.q job83.mesh job83.rule := by decide +kernel
private theorem p83_0 : Band.Tight.layer book83 job83 allowance83 0 = true := by decide +kernel
private theorem p83_1 : Band.Tight.layer book83 job83 allowance83 1 = true := by decide +kernel
private theorem p83_2 : Band.Tight.layer book83 job83 allowance83 2 = true := by decide +kernel
private theorem p83_3 : Band.Tight.layer book83 job83 allowance83 3 = true := by decide +kernel
private theorem p83_4 : Band.Tight.layer book83 job83 allowance83 4 = true := by decide +kernel
private theorem p83_5 : Band.Tight.layer book83 job83 allowance83 5 = true := by decide +kernel
private theorem p83_6 : Band.Tight.layer book83 job83 allowance83 6 = true := by decide +kernel
private theorem p83_7 : Band.Tight.layer book83 job83 allowance83 7 = true := by decide +kernel
private theorem p83_8 : Band.Tight.layer book83 job83 allowance83 8 = true := by decide +kernel
private theorem p83_9 : Band.Tight.layer book83 job83 allowance83 9 = true := by decide +kernel
private theorem p83_10 : Band.Tight.layer book83 job83 allowance83 10 = true := by decide +kernel
private theorem p83_11 : Band.Tight.layer book83 job83 allowance83 11 = true := by decide +kernel
private theorem p83_12 : Band.Tight.layer book83 job83 allowance83 12 = true := by decide +kernel
private theorem p83_13 : Band.Tight.layer book83 job83 allowance83 13 = true := by decide +kernel
private theorem p83_14 : Band.Tight.layer book83 job83 allowance83 14 = true := by decide +kernel
private theorem p83_15 : Band.Tight.layer book83 job83 allowance83 15 = true := by decide +kernel
private theorem p83_16 : Band.Tight.layer book83 job83 allowance83 16 = true := by decide +kernel
private theorem p83_17 : Band.Tight.layer book83 job83 allowance83 17 = true := by decide +kernel
private theorem p83_18 : Band.Tight.layer book83 job83 allowance83 18 = true := by decide +kernel
private theorem p83_19 : Band.Tight.layer book83 job83 allowance83 19 = true := by decide +kernel
private theorem p83_20 : Band.Tight.layer book83 job83 allowance83 20 = true := by decide +kernel

theorem scan83 : Band.Tight.Scan book83 job83 allowance83 :=
  ⟨p83_0,p83_1,p83_2,p83_3,p83_4,p83_5,p83_6,p83_7,p83_8,p83_9,p83_10,p83_11,p83_12,p83_13,p83_14,p83_15,p83_16,p83_17,p83_18,p83_19,p83_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan83
