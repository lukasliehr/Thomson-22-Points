import T22.FaceWideTight
import T22.FaceMarkedData60

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs60 : book60.rates.valid witness60.q job60.mesh job60.rule := by decide +kernel
private theorem p60_0 : Band.Tight.layer book60 job60 allowance60 0 = true := by decide +kernel
private theorem p60_1 : Band.Tight.layer book60 job60 allowance60 1 = true := by decide +kernel
private theorem p60_2 : Band.Tight.layer book60 job60 allowance60 2 = true := by decide +kernel
private theorem p60_3 : Band.Tight.layer book60 job60 allowance60 3 = true := by decide +kernel
private theorem p60_4 : Band.Tight.layer book60 job60 allowance60 4 = true := by decide +kernel
private theorem p60_5 : Band.Tight.layer book60 job60 allowance60 5 = true := by decide +kernel
private theorem p60_6 : Band.Tight.layer book60 job60 allowance60 6 = true := by decide +kernel
private theorem p60_7 : Band.Tight.layer book60 job60 allowance60 7 = true := by decide +kernel
private theorem p60_8 : Band.Tight.layer book60 job60 allowance60 8 = true := by decide +kernel
private theorem p60_9 : Band.Tight.layer book60 job60 allowance60 9 = true := by decide +kernel
private theorem p60_10 : Band.Tight.layer book60 job60 allowance60 10 = true := by decide +kernel
private theorem p60_11 : Band.Tight.layer book60 job60 allowance60 11 = true := by decide +kernel
private theorem p60_12 : Band.Tight.layer book60 job60 allowance60 12 = true := by decide +kernel
private theorem p60_13 : Band.Tight.layer book60 job60 allowance60 13 = true := by decide +kernel
private theorem p60_14 : Band.Tight.layer book60 job60 allowance60 14 = true := by decide +kernel
private theorem p60_15 : Band.Tight.layer book60 job60 allowance60 15 = true := by decide +kernel
private theorem p60_16 : Band.Tight.layer book60 job60 allowance60 16 = true := by decide +kernel
private theorem p60_17 : Band.Tight.layer book60 job60 allowance60 17 = true := by decide +kernel
private theorem p60_18 : Band.Tight.layer book60 job60 allowance60 18 = true := by decide +kernel
private theorem p60_19 : Band.Tight.layer book60 job60 allowance60 19 = true := by decide +kernel
private theorem p60_20 : Band.Tight.layer book60 job60 allowance60 20 = true := by decide +kernel

theorem scan60 : Band.Tight.Scan book60 job60 allowance60 :=
  ⟨p60_0,p60_1,p60_2,p60_3,p60_4,p60_5,p60_6,p60_7,p60_8,p60_9,p60_10,p60_11,p60_12,p60_13,p60_14,p60_15,p60_16,p60_17,p60_18,p60_19,p60_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan60
