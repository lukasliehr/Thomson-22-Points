import T22.FaceWideTight
import T22.FaceMarkedData35

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs35 : book35.rates.valid witness35.q job35.mesh job35.rule := by decide +kernel
private theorem p35_0 : Band.Tight.layer book35 job35 allowance35 0 = true := by decide +kernel
private theorem p35_1 : Band.Tight.layer book35 job35 allowance35 1 = true := by decide +kernel
private theorem p35_2 : Band.Tight.layer book35 job35 allowance35 2 = true := by decide +kernel
private theorem p35_3 : Band.Tight.layer book35 job35 allowance35 3 = true := by decide +kernel
private theorem p35_4 : Band.Tight.layer book35 job35 allowance35 4 = true := by decide +kernel
private theorem p35_5 : Band.Tight.layer book35 job35 allowance35 5 = true := by decide +kernel
private theorem p35_6 : Band.Tight.layer book35 job35 allowance35 6 = true := by decide +kernel
private theorem p35_7 : Band.Tight.layer book35 job35 allowance35 7 = true := by decide +kernel
private theorem p35_8 : Band.Tight.layer book35 job35 allowance35 8 = true := by decide +kernel
private theorem p35_9 : Band.Tight.layer book35 job35 allowance35 9 = true := by decide +kernel
private theorem p35_10 : Band.Tight.layer book35 job35 allowance35 10 = true := by decide +kernel
private theorem p35_11 : Band.Tight.layer book35 job35 allowance35 11 = true := by decide +kernel
private theorem p35_12 : Band.Tight.layer book35 job35 allowance35 12 = true := by decide +kernel
private theorem p35_13 : Band.Tight.layer book35 job35 allowance35 13 = true := by decide +kernel
private theorem p35_14 : Band.Tight.layer book35 job35 allowance35 14 = true := by decide +kernel
private theorem p35_15 : Band.Tight.layer book35 job35 allowance35 15 = true := by decide +kernel
private theorem p35_16 : Band.Tight.layer book35 job35 allowance35 16 = true := by decide +kernel
private theorem p35_17 : Band.Tight.layer book35 job35 allowance35 17 = true := by decide +kernel
private theorem p35_18 : Band.Tight.layer book35 job35 allowance35 18 = true := by decide +kernel
private theorem p35_19 : Band.Tight.layer book35 job35 allowance35 19 = true := by decide +kernel
private theorem p35_20 : Band.Tight.layer book35 job35 allowance35 20 = true := by decide +kernel

theorem scan35 : Band.Tight.Scan book35 job35 allowance35 :=
  ⟨p35_0,p35_1,p35_2,p35_3,p35_4,p35_5,p35_6,p35_7,p35_8,p35_9,p35_10,p35_11,p35_12,p35_13,p35_14,p35_15,p35_16,p35_17,p35_18,p35_19,p35_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan35
