import T22.FaceMarkedScan
import T22.FaceMarkedData91

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs91 : book91.rates.valid witness91.q job91.mesh job91.rule := by decide +kernel
private theorem p91_0 : book91.layer job91 false 0 = true := by decide +kernel
private theorem p91_1 : book91.layer job91 false 1 = true := by decide +kernel
private theorem p91_2 : book91.layer job91 false 2 = true := by decide +kernel
private theorem p91_3 : book91.layer job91 false 3 = true := by decide +kernel
private theorem p91_4 : book91.layer job91 false 4 = true := by decide +kernel
private theorem p91_5 : book91.layer job91 false 5 = true := by decide +kernel
private theorem p91_6 : book91.layer job91 false 6 = true := by decide +kernel
private theorem p91_7 : book91.layer job91 false 7 = true := by decide +kernel
private theorem p91_8 : book91.layer job91 false 8 = true := by decide +kernel
private theorem p91_9 : book91.layer job91 false 9 = true := by decide +kernel
private theorem p91_10 : book91.layer job91 false 10 = true := by decide +kernel
private theorem p91_11 : book91.layer job91 false 11 = true := by decide +kernel
private theorem p91_12 : book91.layer job91 false 12 = true := by decide +kernel
private theorem p91_13 : book91.layer job91 false 13 = true := by decide +kernel
private theorem p91_14 : book91.layer job91 false 14 = true := by decide +kernel
private theorem p91_15 : book91.layer job91 false 15 = true := by decide +kernel
private theorem p91_16 : book91.layer job91 false 16 = true := by decide +kernel
private theorem p91_17 : book91.layer job91 false 17 = true := by decide +kernel
private theorem p91_18 : book91.layer job91 false 18 = true := by decide +kernel
private theorem p91_19 : book91.layer job91 false 19 = true := by decide +kernel
private theorem p91_20 : book91.layer job91 false 20 = true := by decide +kernel

theorem scan91 : book91.Scan job91 false :=
  ⟨p91_0,p91_1,p91_2,p91_3,p91_4,p91_5,p91_6,p91_7,p91_8,p91_9,p91_10,p91_11,p91_12,p91_13,p91_14,p91_15,p91_16,p91_17,p91_18,p91_19,p91_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan91
