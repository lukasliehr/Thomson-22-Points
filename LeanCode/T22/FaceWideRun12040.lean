import T22.FaceWideData12040

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs12040 : book12040.rates.valid wideWitness12040.q job12040.mesh job12040.rule := by decide +kernel
private theorem e12040_0 : Tight.layer book12040 job12040 allowance12040 0 = true := by decide +kernel
private theorem e12040_1 : Tight.layer book12040 job12040 allowance12040 1 = true := by decide +kernel
private theorem e12040_2 : Tight.layer book12040 job12040 allowance12040 2 = true := by decide +kernel
private theorem e12040_3 : Tight.layer book12040 job12040 allowance12040 3 = true := by decide +kernel
private theorem e12040_4 : Tight.layer book12040 job12040 allowance12040 4 = true := by decide +kernel
private theorem e12040_5 : Tight.layer book12040 job12040 allowance12040 5 = true := by decide +kernel
private theorem e12040_6 : Tight.layer book12040 job12040 allowance12040 6 = true := by decide +kernel
private theorem e12040_7 : Tight.layer book12040 job12040 allowance12040 7 = true := by decide +kernel
private theorem e12040_8 : Tight.layer book12040 job12040 allowance12040 8 = true := by decide +kernel
private theorem e12040_9 : Tight.layer book12040 job12040 allowance12040 9 = true := by decide +kernel
private theorem e12040_10 : Tight.layer book12040 job12040 allowance12040 10 = true := by decide +kernel
private theorem e12040_11 : Tight.layer book12040 job12040 allowance12040 11 = true := by decide +kernel
private theorem e12040_12 : Tight.layer book12040 job12040 allowance12040 12 = true := by decide +kernel
private theorem e12040_13 : Tight.layer book12040 job12040 allowance12040 13 = true := by decide +kernel
private theorem e12040_14 : Tight.layer book12040 job12040 allowance12040 14 = true := by decide +kernel
private theorem e12040_15 : Tight.layer book12040 job12040 allowance12040 15 = true := by decide +kernel
private theorem e12040_16 : Tight.layer book12040 job12040 allowance12040 16 = true := by decide +kernel
private theorem e12040_17 : Tight.layer book12040 job12040 allowance12040 17 = true := by decide +kernel
private theorem e12040_18 : Tight.layer book12040 job12040 allowance12040 18 = true := by decide +kernel
private theorem e12040_19 : Tight.layer book12040 job12040 allowance12040 19 = true := by decide +kernel
private theorem e12040_20 : Tight.layer book12040 job12040 allowance12040 20 = true := by decide +kernel

theorem scan12040 : Tight.Scan book12040 job12040 allowance12040 :=
  ⟨e12040_0,e12040_1,e12040_2,e12040_3,e12040_4,e12040_5,e12040_6,e12040_7,e12040_8,e12040_9,e12040_10,e12040_11,e12040_12,e12040_13,e12040_14,e12040_15,e12040_16,e12040_17,e12040_18,e12040_19,e12040_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan12040
