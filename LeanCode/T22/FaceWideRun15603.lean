import T22.FaceWideData15603

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs15603 : book15603.rates.valid wideWitness15603.q job15603.mesh job15603.rule := by decide +kernel
private theorem e15603_0 : Tight.layer book15603 job15603 allowance15603 0 = true := by decide +kernel
private theorem e15603_1 : Tight.layer book15603 job15603 allowance15603 1 = true := by decide +kernel
private theorem e15603_2 : Tight.layer book15603 job15603 allowance15603 2 = true := by decide +kernel
private theorem e15603_3 : Tight.layer book15603 job15603 allowance15603 3 = true := by decide +kernel
private theorem e15603_4 : Tight.layer book15603 job15603 allowance15603 4 = true := by decide +kernel
private theorem e15603_5 : Tight.layer book15603 job15603 allowance15603 5 = true := by decide +kernel
private theorem e15603_6 : Tight.layer book15603 job15603 allowance15603 6 = true := by decide +kernel
private theorem e15603_7 : Tight.layer book15603 job15603 allowance15603 7 = true := by decide +kernel
private theorem e15603_8 : Tight.layer book15603 job15603 allowance15603 8 = true := by decide +kernel
private theorem e15603_9 : Tight.layer book15603 job15603 allowance15603 9 = true := by decide +kernel
private theorem e15603_10 : Tight.layer book15603 job15603 allowance15603 10 = true := by decide +kernel
private theorem e15603_11 : Tight.layer book15603 job15603 allowance15603 11 = true := by decide +kernel
private theorem e15603_12 : Tight.layer book15603 job15603 allowance15603 12 = true := by decide +kernel
private theorem e15603_13 : Tight.layer book15603 job15603 allowance15603 13 = true := by decide +kernel
private theorem e15603_14 : Tight.layer book15603 job15603 allowance15603 14 = true := by decide +kernel
private theorem e15603_15 : Tight.layer book15603 job15603 allowance15603 15 = true := by decide +kernel
private theorem e15603_16 : Tight.layer book15603 job15603 allowance15603 16 = true := by decide +kernel
private theorem e15603_17 : Tight.layer book15603 job15603 allowance15603 17 = true := by decide +kernel
private theorem e15603_18 : Tight.layer book15603 job15603 allowance15603 18 = true := by decide +kernel
private theorem e15603_19 : Tight.layer book15603 job15603 allowance15603 19 = true := by decide +kernel
private theorem e15603_20 : Tight.layer book15603 job15603 allowance15603 20 = true := by decide +kernel

theorem scan15603 : Tight.Scan book15603 job15603 allowance15603 :=
  ⟨e15603_0,e15603_1,e15603_2,e15603_3,e15603_4,e15603_5,e15603_6,e15603_7,e15603_8,e15603_9,e15603_10,e15603_11,e15603_12,e15603_13,e15603_14,e15603_15,e15603_16,e15603_17,e15603_18,e15603_19,e15603_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan15603
