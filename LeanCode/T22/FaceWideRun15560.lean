import T22.FaceWideData15560

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs15560 : book15560.rates.valid wideWitness15560.q job15560.mesh job15560.rule := by decide +kernel
private theorem e15560_0 : Tight.layer book15560 job15560 allowance15560 0 = true := by decide +kernel
private theorem e15560_1 : Tight.layer book15560 job15560 allowance15560 1 = true := by decide +kernel
private theorem e15560_2 : Tight.layer book15560 job15560 allowance15560 2 = true := by decide +kernel
private theorem e15560_3 : Tight.layer book15560 job15560 allowance15560 3 = true := by decide +kernel
private theorem e15560_4 : Tight.layer book15560 job15560 allowance15560 4 = true := by decide +kernel
private theorem e15560_5 : Tight.layer book15560 job15560 allowance15560 5 = true := by decide +kernel
private theorem e15560_6 : Tight.layer book15560 job15560 allowance15560 6 = true := by decide +kernel
private theorem e15560_7 : Tight.layer book15560 job15560 allowance15560 7 = true := by decide +kernel
private theorem e15560_8 : Tight.layer book15560 job15560 allowance15560 8 = true := by decide +kernel
private theorem e15560_9 : Tight.layer book15560 job15560 allowance15560 9 = true := by decide +kernel
private theorem e15560_10 : Tight.layer book15560 job15560 allowance15560 10 = true := by decide +kernel
private theorem e15560_11 : Tight.layer book15560 job15560 allowance15560 11 = true := by decide +kernel
private theorem e15560_12 : Tight.layer book15560 job15560 allowance15560 12 = true := by decide +kernel
private theorem e15560_13 : Tight.layer book15560 job15560 allowance15560 13 = true := by decide +kernel
private theorem e15560_14 : Tight.layer book15560 job15560 allowance15560 14 = true := by decide +kernel
private theorem e15560_15 : Tight.layer book15560 job15560 allowance15560 15 = true := by decide +kernel
private theorem e15560_16 : Tight.layer book15560 job15560 allowance15560 16 = true := by decide +kernel
private theorem e15560_17 : Tight.layer book15560 job15560 allowance15560 17 = true := by decide +kernel
private theorem e15560_18 : Tight.layer book15560 job15560 allowance15560 18 = true := by decide +kernel
private theorem e15560_19 : Tight.layer book15560 job15560 allowance15560 19 = true := by decide +kernel
private theorem e15560_20 : Tight.layer book15560 job15560 allowance15560 20 = true := by decide +kernel

theorem scan15560 : Tight.Scan book15560 job15560 allowance15560 :=
  ⟨e15560_0,e15560_1,e15560_2,e15560_3,e15560_4,e15560_5,e15560_6,e15560_7,e15560_8,e15560_9,e15560_10,e15560_11,e15560_12,e15560_13,e15560_14,e15560_15,e15560_16,e15560_17,e15560_18,e15560_19,e15560_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan15560
