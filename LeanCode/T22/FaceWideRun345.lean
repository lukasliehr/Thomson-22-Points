import T22.FaceWideData345

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs345 : book345.rates.valid wideWitness345.q job345.mesh job345.rule := by decide +kernel
private theorem e345_0 : Tight.layer book345 job345 allowance345 0 = true := by decide +kernel
private theorem e345_1 : Tight.layer book345 job345 allowance345 1 = true := by decide +kernel
private theorem e345_2 : Tight.layer book345 job345 allowance345 2 = true := by decide +kernel
private theorem e345_3 : Tight.layer book345 job345 allowance345 3 = true := by decide +kernel
private theorem e345_4 : Tight.layer book345 job345 allowance345 4 = true := by decide +kernel
private theorem e345_5 : Tight.layer book345 job345 allowance345 5 = true := by decide +kernel
private theorem e345_6 : Tight.layer book345 job345 allowance345 6 = true := by decide +kernel
private theorem e345_7 : Tight.layer book345 job345 allowance345 7 = true := by decide +kernel
private theorem e345_8 : Tight.layer book345 job345 allowance345 8 = true := by decide +kernel
private theorem e345_9 : Tight.layer book345 job345 allowance345 9 = true := by decide +kernel
private theorem e345_10 : Tight.layer book345 job345 allowance345 10 = true := by decide +kernel
private theorem e345_11 : Tight.layer book345 job345 allowance345 11 = true := by decide +kernel
private theorem e345_12 : Tight.layer book345 job345 allowance345 12 = true := by decide +kernel
private theorem e345_13 : Tight.layer book345 job345 allowance345 13 = true := by decide +kernel
private theorem e345_14 : Tight.layer book345 job345 allowance345 14 = true := by decide +kernel
private theorem e345_15 : Tight.layer book345 job345 allowance345 15 = true := by decide +kernel
private theorem e345_16 : Tight.layer book345 job345 allowance345 16 = true := by decide +kernel
private theorem e345_17 : Tight.layer book345 job345 allowance345 17 = true := by decide +kernel
private theorem e345_18 : Tight.layer book345 job345 allowance345 18 = true := by decide +kernel
private theorem e345_19 : Tight.layer book345 job345 allowance345 19 = true := by decide +kernel
private theorem e345_20 : Tight.layer book345 job345 allowance345 20 = true := by decide +kernel

theorem scan345 : Tight.Scan book345 job345 allowance345 :=
  ⟨e345_0,e345_1,e345_2,e345_3,e345_4,e345_5,e345_6,e345_7,e345_8,e345_9,e345_10,e345_11,e345_12,e345_13,e345_14,e345_15,e345_16,e345_17,e345_18,e345_19,e345_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan345
