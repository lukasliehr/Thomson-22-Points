import T22.FaceWideData15502

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs15502 : book15502.rates.valid wideWitness15502.q job15502.mesh job15502.rule := by decide +kernel
private theorem e15502_0 : Tight.layer book15502 job15502 allowance15502 0 = true := by decide +kernel
private theorem e15502_1 : Tight.layer book15502 job15502 allowance15502 1 = true := by decide +kernel
private theorem e15502_2 : Tight.layer book15502 job15502 allowance15502 2 = true := by decide +kernel
private theorem e15502_3 : Tight.layer book15502 job15502 allowance15502 3 = true := by decide +kernel
private theorem e15502_4 : Tight.layer book15502 job15502 allowance15502 4 = true := by decide +kernel
private theorem e15502_5 : Tight.layer book15502 job15502 allowance15502 5 = true := by decide +kernel
private theorem e15502_6 : Tight.layer book15502 job15502 allowance15502 6 = true := by decide +kernel
private theorem e15502_7 : Tight.layer book15502 job15502 allowance15502 7 = true := by decide +kernel
private theorem e15502_8 : Tight.layer book15502 job15502 allowance15502 8 = true := by decide +kernel
private theorem e15502_9 : Tight.layer book15502 job15502 allowance15502 9 = true := by decide +kernel
private theorem e15502_10 : Tight.layer book15502 job15502 allowance15502 10 = true := by decide +kernel
private theorem e15502_11 : Tight.layer book15502 job15502 allowance15502 11 = true := by decide +kernel
private theorem e15502_12 : Tight.layer book15502 job15502 allowance15502 12 = true := by decide +kernel
private theorem e15502_13 : Tight.layer book15502 job15502 allowance15502 13 = true := by decide +kernel
private theorem e15502_14 : Tight.layer book15502 job15502 allowance15502 14 = true := by decide +kernel
private theorem e15502_15 : Tight.layer book15502 job15502 allowance15502 15 = true := by decide +kernel
private theorem e15502_16 : Tight.layer book15502 job15502 allowance15502 16 = true := by decide +kernel
private theorem e15502_17 : Tight.layer book15502 job15502 allowance15502 17 = true := by decide +kernel
private theorem e15502_18 : Tight.layer book15502 job15502 allowance15502 18 = true := by decide +kernel
private theorem e15502_19 : Tight.layer book15502 job15502 allowance15502 19 = true := by decide +kernel
private theorem e15502_20 : Tight.layer book15502 job15502 allowance15502 20 = true := by decide +kernel

theorem scan15502 : Tight.Scan book15502 job15502 allowance15502 :=
  ⟨e15502_0,e15502_1,e15502_2,e15502_3,e15502_4,e15502_5,e15502_6,e15502_7,e15502_8,e15502_9,e15502_10,e15502_11,e15502_12,e15502_13,e15502_14,e15502_15,e15502_16,e15502_17,e15502_18,e15502_19,e15502_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan15502
