import T22.FaceWideData7150

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs7150 : book7150.rates.valid wideWitness7150.q job7150.mesh job7150.rule := by decide +kernel
private theorem e7150_0 : Tight.layer book7150 job7150 allowance7150 0 = true := by decide +kernel
private theorem e7150_1 : Tight.layer book7150 job7150 allowance7150 1 = true := by decide +kernel
private theorem e7150_2 : Tight.layer book7150 job7150 allowance7150 2 = true := by decide +kernel
private theorem e7150_3 : Tight.layer book7150 job7150 allowance7150 3 = true := by decide +kernel
private theorem e7150_4 : Tight.layer book7150 job7150 allowance7150 4 = true := by decide +kernel
private theorem e7150_5 : Tight.layer book7150 job7150 allowance7150 5 = true := by decide +kernel
private theorem e7150_6 : Tight.layer book7150 job7150 allowance7150 6 = true := by decide +kernel
private theorem e7150_7 : Tight.layer book7150 job7150 allowance7150 7 = true := by decide +kernel
private theorem e7150_8 : Tight.layer book7150 job7150 allowance7150 8 = true := by decide +kernel
private theorem e7150_9 : Tight.layer book7150 job7150 allowance7150 9 = true := by decide +kernel
private theorem e7150_10 : Tight.layer book7150 job7150 allowance7150 10 = true := by decide +kernel
private theorem e7150_11 : Tight.layer book7150 job7150 allowance7150 11 = true := by decide +kernel
private theorem e7150_12 : Tight.layer book7150 job7150 allowance7150 12 = true := by decide +kernel
private theorem e7150_13 : Tight.layer book7150 job7150 allowance7150 13 = true := by decide +kernel
private theorem e7150_14 : Tight.layer book7150 job7150 allowance7150 14 = true := by decide +kernel
private theorem e7150_15 : Tight.layer book7150 job7150 allowance7150 15 = true := by decide +kernel
private theorem e7150_16 : Tight.layer book7150 job7150 allowance7150 16 = true := by decide +kernel
private theorem e7150_17 : Tight.layer book7150 job7150 allowance7150 17 = true := by decide +kernel
private theorem e7150_18 : Tight.layer book7150 job7150 allowance7150 18 = true := by decide +kernel
private theorem e7150_19 : Tight.layer book7150 job7150 allowance7150 19 = true := by decide +kernel
private theorem e7150_20 : Tight.layer book7150 job7150 allowance7150 20 = true := by decide +kernel

theorem scan7150 : Tight.Scan book7150 job7150 allowance7150 :=
  ⟨e7150_0,e7150_1,e7150_2,e7150_3,e7150_4,e7150_5,e7150_6,e7150_7,e7150_8,e7150_9,e7150_10,e7150_11,e7150_12,e7150_13,e7150_14,e7150_15,e7150_16,e7150_17,e7150_18,e7150_19,e7150_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan7150
