import T22.FaceWideData7128

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs7128 : book7128.rates.valid wideWitness7128.q job7128.mesh job7128.rule := by decide +kernel
private theorem e7128_0 : Tight.layer book7128 job7128 allowance7128 0 = true := by decide +kernel
private theorem e7128_1 : Tight.layer book7128 job7128 allowance7128 1 = true := by decide +kernel
private theorem e7128_2 : Tight.layer book7128 job7128 allowance7128 2 = true := by decide +kernel
private theorem e7128_3 : Tight.layer book7128 job7128 allowance7128 3 = true := by decide +kernel
private theorem e7128_4 : Tight.layer book7128 job7128 allowance7128 4 = true := by decide +kernel
private theorem e7128_5 : Tight.layer book7128 job7128 allowance7128 5 = true := by decide +kernel
private theorem e7128_6 : Tight.layer book7128 job7128 allowance7128 6 = true := by decide +kernel
private theorem e7128_7 : Tight.layer book7128 job7128 allowance7128 7 = true := by decide +kernel
private theorem e7128_8 : Tight.layer book7128 job7128 allowance7128 8 = true := by decide +kernel
private theorem e7128_9 : Tight.layer book7128 job7128 allowance7128 9 = true := by decide +kernel
private theorem e7128_10 : Tight.layer book7128 job7128 allowance7128 10 = true := by decide +kernel
private theorem e7128_11 : Tight.layer book7128 job7128 allowance7128 11 = true := by decide +kernel
private theorem e7128_12 : Tight.layer book7128 job7128 allowance7128 12 = true := by decide +kernel
private theorem e7128_13 : Tight.layer book7128 job7128 allowance7128 13 = true := by decide +kernel
private theorem e7128_14 : Tight.layer book7128 job7128 allowance7128 14 = true := by decide +kernel
private theorem e7128_15 : Tight.layer book7128 job7128 allowance7128 15 = true := by decide +kernel
private theorem e7128_16 : Tight.layer book7128 job7128 allowance7128 16 = true := by decide +kernel
private theorem e7128_17 : Tight.layer book7128 job7128 allowance7128 17 = true := by decide +kernel
private theorem e7128_18 : Tight.layer book7128 job7128 allowance7128 18 = true := by decide +kernel
private theorem e7128_19 : Tight.layer book7128 job7128 allowance7128 19 = true := by decide +kernel
private theorem e7128_20 : Tight.layer book7128 job7128 allowance7128 20 = true := by decide +kernel

theorem scan7128 : Tight.Scan book7128 job7128 allowance7128 :=
  ⟨e7128_0,e7128_1,e7128_2,e7128_3,e7128_4,e7128_5,e7128_6,e7128_7,e7128_8,e7128_9,e7128_10,e7128_11,e7128_12,e7128_13,e7128_14,e7128_15,e7128_16,e7128_17,e7128_18,e7128_19,e7128_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan7128
