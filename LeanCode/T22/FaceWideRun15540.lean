import T22.FaceWideData15540

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs15540 : book15540.rates.valid wideWitness15540.q job15540.mesh job15540.rule := by decide +kernel
private theorem e15540_0 : Tight.layer book15540 job15540 allowance15540 0 = true := by decide +kernel
private theorem e15540_1 : Tight.layer book15540 job15540 allowance15540 1 = true := by decide +kernel
private theorem e15540_2 : Tight.layer book15540 job15540 allowance15540 2 = true := by decide +kernel
private theorem e15540_3 : Tight.layer book15540 job15540 allowance15540 3 = true := by decide +kernel
private theorem e15540_4 : Tight.layer book15540 job15540 allowance15540 4 = true := by decide +kernel
private theorem e15540_5 : Tight.layer book15540 job15540 allowance15540 5 = true := by decide +kernel
private theorem e15540_6 : Tight.layer book15540 job15540 allowance15540 6 = true := by decide +kernel
private theorem e15540_7 : Tight.layer book15540 job15540 allowance15540 7 = true := by decide +kernel
private theorem e15540_8 : Tight.layer book15540 job15540 allowance15540 8 = true := by decide +kernel
private theorem e15540_9 : Tight.layer book15540 job15540 allowance15540 9 = true := by decide +kernel
private theorem e15540_10 : Tight.layer book15540 job15540 allowance15540 10 = true := by decide +kernel
private theorem e15540_11 : Tight.layer book15540 job15540 allowance15540 11 = true := by decide +kernel
private theorem e15540_12 : Tight.layer book15540 job15540 allowance15540 12 = true := by decide +kernel
private theorem e15540_13 : Tight.layer book15540 job15540 allowance15540 13 = true := by decide +kernel
private theorem e15540_14 : Tight.layer book15540 job15540 allowance15540 14 = true := by decide +kernel
private theorem e15540_15 : Tight.layer book15540 job15540 allowance15540 15 = true := by decide +kernel
private theorem e15540_16 : Tight.layer book15540 job15540 allowance15540 16 = true := by decide +kernel
private theorem e15540_17 : Tight.layer book15540 job15540 allowance15540 17 = true := by decide +kernel
private theorem e15540_18 : Tight.layer book15540 job15540 allowance15540 18 = true := by decide +kernel
private theorem e15540_19 : Tight.layer book15540 job15540 allowance15540 19 = true := by decide +kernel
private theorem e15540_20 : Tight.layer book15540 job15540 allowance15540 20 = true := by decide +kernel

theorem scan15540 : Tight.Scan book15540 job15540 allowance15540 :=
  ⟨e15540_0,e15540_1,e15540_2,e15540_3,e15540_4,e15540_5,e15540_6,e15540_7,e15540_8,e15540_9,e15540_10,e15540_11,e15540_12,e15540_13,e15540_14,e15540_15,e15540_16,e15540_17,e15540_18,e15540_19,e15540_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan15540
