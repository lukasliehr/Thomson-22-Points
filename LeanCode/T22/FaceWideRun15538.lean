import T22.FaceWideData15538

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs15538 : book15538.rates.valid wideWitness15538.q job15538.mesh job15538.rule := by decide +kernel
private theorem e15538_0 : Tight.layer book15538 job15538 allowance15538 0 = true := by decide +kernel
private theorem e15538_1 : Tight.layer book15538 job15538 allowance15538 1 = true := by decide +kernel
private theorem e15538_2 : Tight.layer book15538 job15538 allowance15538 2 = true := by decide +kernel
private theorem e15538_3 : Tight.layer book15538 job15538 allowance15538 3 = true := by decide +kernel
private theorem e15538_4 : Tight.layer book15538 job15538 allowance15538 4 = true := by decide +kernel
private theorem e15538_5 : Tight.layer book15538 job15538 allowance15538 5 = true := by decide +kernel
private theorem e15538_6 : Tight.layer book15538 job15538 allowance15538 6 = true := by decide +kernel
private theorem e15538_7 : Tight.layer book15538 job15538 allowance15538 7 = true := by decide +kernel
private theorem e15538_8 : Tight.layer book15538 job15538 allowance15538 8 = true := by decide +kernel
private theorem e15538_9 : Tight.layer book15538 job15538 allowance15538 9 = true := by decide +kernel
private theorem e15538_10 : Tight.layer book15538 job15538 allowance15538 10 = true := by decide +kernel
private theorem e15538_11 : Tight.layer book15538 job15538 allowance15538 11 = true := by decide +kernel
private theorem e15538_12 : Tight.layer book15538 job15538 allowance15538 12 = true := by decide +kernel
private theorem e15538_13 : Tight.layer book15538 job15538 allowance15538 13 = true := by decide +kernel
private theorem e15538_14 : Tight.layer book15538 job15538 allowance15538 14 = true := by decide +kernel
private theorem e15538_15 : Tight.layer book15538 job15538 allowance15538 15 = true := by decide +kernel
private theorem e15538_16 : Tight.layer book15538 job15538 allowance15538 16 = true := by decide +kernel
private theorem e15538_17 : Tight.layer book15538 job15538 allowance15538 17 = true := by decide +kernel
private theorem e15538_18 : Tight.layer book15538 job15538 allowance15538 18 = true := by decide +kernel
private theorem e15538_19 : Tight.layer book15538 job15538 allowance15538 19 = true := by decide +kernel
private theorem e15538_20 : Tight.layer book15538 job15538 allowance15538 20 = true := by decide +kernel

theorem scan15538 : Tight.Scan book15538 job15538 allowance15538 :=
  ⟨e15538_0,e15538_1,e15538_2,e15538_3,e15538_4,e15538_5,e15538_6,e15538_7,e15538_8,e15538_9,e15538_10,e15538_11,e15538_12,e15538_13,e15538_14,e15538_15,e15538_16,e15538_17,e15538_18,e15538_19,e15538_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan15538
