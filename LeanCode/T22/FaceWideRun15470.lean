import T22.FaceWideData15470

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs15470 : book15470.rates.valid wideWitness15470.q job15470.mesh job15470.rule := by decide +kernel
private theorem e15470_0 : Tight.layer book15470 job15470 allowance15470 0 = true := by decide +kernel
private theorem e15470_1 : Tight.layer book15470 job15470 allowance15470 1 = true := by decide +kernel
private theorem e15470_2 : Tight.layer book15470 job15470 allowance15470 2 = true := by decide +kernel
private theorem e15470_3 : Tight.layer book15470 job15470 allowance15470 3 = true := by decide +kernel
private theorem e15470_4 : Tight.layer book15470 job15470 allowance15470 4 = true := by decide +kernel
private theorem e15470_5 : Tight.layer book15470 job15470 allowance15470 5 = true := by decide +kernel
private theorem e15470_6 : Tight.layer book15470 job15470 allowance15470 6 = true := by decide +kernel
private theorem e15470_7 : Tight.layer book15470 job15470 allowance15470 7 = true := by decide +kernel
private theorem e15470_8 : Tight.layer book15470 job15470 allowance15470 8 = true := by decide +kernel
private theorem e15470_9 : Tight.layer book15470 job15470 allowance15470 9 = true := by decide +kernel
private theorem e15470_10 : Tight.layer book15470 job15470 allowance15470 10 = true := by decide +kernel
private theorem e15470_11 : Tight.layer book15470 job15470 allowance15470 11 = true := by decide +kernel
private theorem e15470_12 : Tight.layer book15470 job15470 allowance15470 12 = true := by decide +kernel
private theorem e15470_13 : Tight.layer book15470 job15470 allowance15470 13 = true := by decide +kernel
private theorem e15470_14 : Tight.layer book15470 job15470 allowance15470 14 = true := by decide +kernel
private theorem e15470_15 : Tight.layer book15470 job15470 allowance15470 15 = true := by decide +kernel
private theorem e15470_16 : Tight.layer book15470 job15470 allowance15470 16 = true := by decide +kernel
private theorem e15470_17 : Tight.layer book15470 job15470 allowance15470 17 = true := by decide +kernel
private theorem e15470_18 : Tight.layer book15470 job15470 allowance15470 18 = true := by decide +kernel
private theorem e15470_19 : Tight.layer book15470 job15470 allowance15470 19 = true := by decide +kernel
private theorem e15470_20 : Tight.layer book15470 job15470 allowance15470 20 = true := by decide +kernel

theorem scan15470 : Tight.Scan book15470 job15470 allowance15470 :=
  ⟨e15470_0,e15470_1,e15470_2,e15470_3,e15470_4,e15470_5,e15470_6,e15470_7,e15470_8,e15470_9,e15470_10,e15470_11,e15470_12,e15470_13,e15470_14,e15470_15,e15470_16,e15470_17,e15470_18,e15470_19,e15470_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan15470
