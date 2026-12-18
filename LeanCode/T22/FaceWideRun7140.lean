import T22.FaceWideData7140

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs7140 : book7140.rates.valid wideWitness7140.q job7140.mesh job7140.rule := by decide +kernel
private theorem e7140_0 : Tight.layer book7140 job7140 allowance7140 0 = true := by decide +kernel
private theorem e7140_1 : Tight.layer book7140 job7140 allowance7140 1 = true := by decide +kernel
private theorem e7140_2 : Tight.layer book7140 job7140 allowance7140 2 = true := by decide +kernel
private theorem e7140_3 : Tight.layer book7140 job7140 allowance7140 3 = true := by decide +kernel
private theorem e7140_4 : Tight.layer book7140 job7140 allowance7140 4 = true := by decide +kernel
private theorem e7140_5 : Tight.layer book7140 job7140 allowance7140 5 = true := by decide +kernel
private theorem e7140_6 : Tight.layer book7140 job7140 allowance7140 6 = true := by decide +kernel
private theorem e7140_7 : Tight.layer book7140 job7140 allowance7140 7 = true := by decide +kernel
private theorem e7140_8 : Tight.layer book7140 job7140 allowance7140 8 = true := by decide +kernel
private theorem e7140_9 : Tight.layer book7140 job7140 allowance7140 9 = true := by decide +kernel
private theorem e7140_10 : Tight.layer book7140 job7140 allowance7140 10 = true := by decide +kernel
private theorem e7140_11 : Tight.layer book7140 job7140 allowance7140 11 = true := by decide +kernel
private theorem e7140_12 : Tight.layer book7140 job7140 allowance7140 12 = true := by decide +kernel
private theorem e7140_13 : Tight.layer book7140 job7140 allowance7140 13 = true := by decide +kernel
private theorem e7140_14 : Tight.layer book7140 job7140 allowance7140 14 = true := by decide +kernel
private theorem e7140_15 : Tight.layer book7140 job7140 allowance7140 15 = true := by decide +kernel
private theorem e7140_16 : Tight.layer book7140 job7140 allowance7140 16 = true := by decide +kernel
private theorem e7140_17 : Tight.layer book7140 job7140 allowance7140 17 = true := by decide +kernel
private theorem e7140_18 : Tight.layer book7140 job7140 allowance7140 18 = true := by decide +kernel
private theorem e7140_19 : Tight.layer book7140 job7140 allowance7140 19 = true := by decide +kernel
private theorem e7140_20 : Tight.layer book7140 job7140 allowance7140 20 = true := by decide +kernel

theorem scan7140 : Tight.Scan book7140 job7140 allowance7140 :=
  ⟨e7140_0,e7140_1,e7140_2,e7140_3,e7140_4,e7140_5,e7140_6,e7140_7,e7140_8,e7140_9,e7140_10,e7140_11,e7140_12,e7140_13,e7140_14,e7140_15,e7140_16,e7140_17,e7140_18,e7140_19,e7140_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan7140
