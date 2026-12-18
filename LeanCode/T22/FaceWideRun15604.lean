import T22.FaceWideData15604

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs15604 : book15604.rates.valid wideWitness15604.q job15604.mesh job15604.rule := by decide +kernel
private theorem e15604_0 : Tight.layer book15604 job15604 allowance15604 0 = true := by decide +kernel
private theorem e15604_1 : Tight.layer book15604 job15604 allowance15604 1 = true := by decide +kernel
private theorem e15604_2 : Tight.layer book15604 job15604 allowance15604 2 = true := by decide +kernel
private theorem e15604_3 : Tight.layer book15604 job15604 allowance15604 3 = true := by decide +kernel
private theorem e15604_4 : Tight.layer book15604 job15604 allowance15604 4 = true := by decide +kernel
private theorem e15604_5 : Tight.layer book15604 job15604 allowance15604 5 = true := by decide +kernel
private theorem e15604_6 : Tight.layer book15604 job15604 allowance15604 6 = true := by decide +kernel
private theorem e15604_7 : Tight.layer book15604 job15604 allowance15604 7 = true := by decide +kernel
private theorem e15604_8 : Tight.layer book15604 job15604 allowance15604 8 = true := by decide +kernel
private theorem e15604_9 : Tight.layer book15604 job15604 allowance15604 9 = true := by decide +kernel
private theorem e15604_10 : Tight.layer book15604 job15604 allowance15604 10 = true := by decide +kernel
private theorem e15604_11 : Tight.layer book15604 job15604 allowance15604 11 = true := by decide +kernel
private theorem e15604_12 : Tight.layer book15604 job15604 allowance15604 12 = true := by decide +kernel
private theorem e15604_13 : Tight.layer book15604 job15604 allowance15604 13 = true := by decide +kernel
private theorem e15604_14 : Tight.layer book15604 job15604 allowance15604 14 = true := by decide +kernel
private theorem e15604_15 : Tight.layer book15604 job15604 allowance15604 15 = true := by decide +kernel
private theorem e15604_16 : Tight.layer book15604 job15604 allowance15604 16 = true := by decide +kernel
private theorem e15604_17 : Tight.layer book15604 job15604 allowance15604 17 = true := by decide +kernel
private theorem e15604_18 : Tight.layer book15604 job15604 allowance15604 18 = true := by decide +kernel
private theorem e15604_19 : Tight.layer book15604 job15604 allowance15604 19 = true := by decide +kernel
private theorem e15604_20 : Tight.layer book15604 job15604 allowance15604 20 = true := by decide +kernel

theorem scan15604 : Tight.Scan book15604 job15604 allowance15604 :=
  ⟨e15604_0,e15604_1,e15604_2,e15604_3,e15604_4,e15604_5,e15604_6,e15604_7,e15604_8,e15604_9,e15604_10,e15604_11,e15604_12,e15604_13,e15604_14,e15604_15,e15604_16,e15604_17,e15604_18,e15604_19,e15604_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan15604
