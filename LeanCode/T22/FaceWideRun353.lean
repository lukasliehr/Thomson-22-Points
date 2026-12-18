import T22.FaceWideData353

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs353 : book353.rates.valid wideWitness353.q job353.mesh job353.rule := by decide +kernel
private theorem e353_0 : Tight.layer book353 job353 allowance353 0 = true := by decide +kernel
private theorem e353_1 : Tight.layer book353 job353 allowance353 1 = true := by decide +kernel
private theorem e353_2 : Tight.layer book353 job353 allowance353 2 = true := by decide +kernel
private theorem e353_3 : Tight.layer book353 job353 allowance353 3 = true := by decide +kernel
private theorem e353_4 : Tight.layer book353 job353 allowance353 4 = true := by decide +kernel
private theorem e353_5 : Tight.layer book353 job353 allowance353 5 = true := by decide +kernel
private theorem e353_6 : Tight.layer book353 job353 allowance353 6 = true := by decide +kernel
private theorem e353_7 : Tight.layer book353 job353 allowance353 7 = true := by decide +kernel
private theorem e353_8 : Tight.layer book353 job353 allowance353 8 = true := by decide +kernel
private theorem e353_9 : Tight.layer book353 job353 allowance353 9 = true := by decide +kernel
private theorem e353_10 : Tight.layer book353 job353 allowance353 10 = true := by decide +kernel
private theorem e353_11 : Tight.layer book353 job353 allowance353 11 = true := by decide +kernel
private theorem e353_12 : Tight.layer book353 job353 allowance353 12 = true := by decide +kernel
private theorem e353_13 : Tight.layer book353 job353 allowance353 13 = true := by decide +kernel
private theorem e353_14 : Tight.layer book353 job353 allowance353 14 = true := by decide +kernel
private theorem e353_15 : Tight.layer book353 job353 allowance353 15 = true := by decide +kernel
private theorem e353_16 : Tight.layer book353 job353 allowance353 16 = true := by decide +kernel
private theorem e353_17 : Tight.layer book353 job353 allowance353 17 = true := by decide +kernel
private theorem e353_18 : Tight.layer book353 job353 allowance353 18 = true := by decide +kernel
private theorem e353_19 : Tight.layer book353 job353 allowance353 19 = true := by decide +kernel
private theorem e353_20 : Tight.layer book353 job353 allowance353 20 = true := by decide +kernel

theorem scan353 : Tight.Scan book353 job353 allowance353 :=
  ⟨e353_0,e353_1,e353_2,e353_3,e353_4,e353_5,e353_6,e353_7,e353_8,e353_9,e353_10,e353_11,e353_12,e353_13,e353_14,e353_15,e353_16,e353_17,e353_18,e353_19,e353_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan353
