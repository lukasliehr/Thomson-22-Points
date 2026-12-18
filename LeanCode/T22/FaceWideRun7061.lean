import T22.FaceWideData7061

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs7061 : book7061.rates.valid wideWitness7061.q job7061.mesh job7061.rule := by decide +kernel
private theorem e7061_0 : Tight.layer book7061 job7061 allowance7061 0 = true := by decide +kernel
private theorem e7061_1 : Tight.layer book7061 job7061 allowance7061 1 = true := by decide +kernel
private theorem e7061_2 : Tight.layer book7061 job7061 allowance7061 2 = true := by decide +kernel
private theorem e7061_3 : Tight.layer book7061 job7061 allowance7061 3 = true := by decide +kernel
private theorem e7061_4 : Tight.layer book7061 job7061 allowance7061 4 = true := by decide +kernel
private theorem e7061_5 : Tight.layer book7061 job7061 allowance7061 5 = true := by decide +kernel
private theorem e7061_6 : Tight.layer book7061 job7061 allowance7061 6 = true := by decide +kernel
private theorem e7061_7 : Tight.layer book7061 job7061 allowance7061 7 = true := by decide +kernel
private theorem e7061_8 : Tight.layer book7061 job7061 allowance7061 8 = true := by decide +kernel
private theorem e7061_9 : Tight.layer book7061 job7061 allowance7061 9 = true := by decide +kernel
private theorem e7061_10 : Tight.layer book7061 job7061 allowance7061 10 = true := by decide +kernel
private theorem e7061_11 : Tight.layer book7061 job7061 allowance7061 11 = true := by decide +kernel
private theorem e7061_12 : Tight.layer book7061 job7061 allowance7061 12 = true := by decide +kernel
private theorem e7061_13 : Tight.layer book7061 job7061 allowance7061 13 = true := by decide +kernel
private theorem e7061_14 : Tight.layer book7061 job7061 allowance7061 14 = true := by decide +kernel
private theorem e7061_15 : Tight.layer book7061 job7061 allowance7061 15 = true := by decide +kernel
private theorem e7061_16 : Tight.layer book7061 job7061 allowance7061 16 = true := by decide +kernel
private theorem e7061_17 : Tight.layer book7061 job7061 allowance7061 17 = true := by decide +kernel
private theorem e7061_18 : Tight.layer book7061 job7061 allowance7061 18 = true := by decide +kernel
private theorem e7061_19 : Tight.layer book7061 job7061 allowance7061 19 = true := by decide +kernel
private theorem e7061_20 : Tight.layer book7061 job7061 allowance7061 20 = true := by decide +kernel

theorem scan7061 : Tight.Scan book7061 job7061 allowance7061 :=
  ⟨e7061_0,e7061_1,e7061_2,e7061_3,e7061_4,e7061_5,e7061_6,e7061_7,e7061_8,e7061_9,e7061_10,e7061_11,e7061_12,e7061_13,e7061_14,e7061_15,e7061_16,e7061_17,e7061_18,e7061_19,e7061_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan7061
