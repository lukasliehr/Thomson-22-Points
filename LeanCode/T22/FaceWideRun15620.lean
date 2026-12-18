import T22.FaceWideData15620

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs15620 : book15620.rates.valid wideWitness15620.q job15620.mesh job15620.rule := by decide +kernel
private theorem e15620_0 : Tight.layer book15620 job15620 allowance15620 0 = true := by decide +kernel
private theorem e15620_1 : Tight.layer book15620 job15620 allowance15620 1 = true := by decide +kernel
private theorem e15620_2 : Tight.layer book15620 job15620 allowance15620 2 = true := by decide +kernel
private theorem e15620_3 : Tight.layer book15620 job15620 allowance15620 3 = true := by decide +kernel
private theorem e15620_4 : Tight.layer book15620 job15620 allowance15620 4 = true := by decide +kernel
private theorem e15620_5 : Tight.layer book15620 job15620 allowance15620 5 = true := by decide +kernel
private theorem e15620_6 : Tight.layer book15620 job15620 allowance15620 6 = true := by decide +kernel
private theorem e15620_7 : Tight.layer book15620 job15620 allowance15620 7 = true := by decide +kernel
private theorem e15620_8 : Tight.layer book15620 job15620 allowance15620 8 = true := by decide +kernel
private theorem e15620_9 : Tight.layer book15620 job15620 allowance15620 9 = true := by decide +kernel
private theorem e15620_10 : Tight.layer book15620 job15620 allowance15620 10 = true := by decide +kernel
private theorem e15620_11 : Tight.layer book15620 job15620 allowance15620 11 = true := by decide +kernel
private theorem e15620_12 : Tight.layer book15620 job15620 allowance15620 12 = true := by decide +kernel
private theorem e15620_13 : Tight.layer book15620 job15620 allowance15620 13 = true := by decide +kernel
private theorem e15620_14 : Tight.layer book15620 job15620 allowance15620 14 = true := by decide +kernel
private theorem e15620_15 : Tight.layer book15620 job15620 allowance15620 15 = true := by decide +kernel
private theorem e15620_16 : Tight.layer book15620 job15620 allowance15620 16 = true := by decide +kernel
private theorem e15620_17 : Tight.layer book15620 job15620 allowance15620 17 = true := by decide +kernel
private theorem e15620_18 : Tight.layer book15620 job15620 allowance15620 18 = true := by decide +kernel
private theorem e15620_19 : Tight.layer book15620 job15620 allowance15620 19 = true := by decide +kernel
private theorem e15620_20 : Tight.layer book15620 job15620 allowance15620 20 = true := by decide +kernel

theorem scan15620 : Tight.Scan book15620 job15620 allowance15620 :=
  ⟨e15620_0,e15620_1,e15620_2,e15620_3,e15620_4,e15620_5,e15620_6,e15620_7,e15620_8,e15620_9,e15620_10,e15620_11,e15620_12,e15620_13,e15620_14,e15620_15,e15620_16,e15620_17,e15620_18,e15620_19,e15620_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan15620
