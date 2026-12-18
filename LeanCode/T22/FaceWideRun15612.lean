import T22.FaceWideData15612

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs15612 : book15612.rates.valid wideWitness15612.q job15612.mesh job15612.rule := by decide +kernel
private theorem e15612_0 : Tight.layer book15612 job15612 allowance15612 0 = true := by decide +kernel
private theorem e15612_1 : Tight.layer book15612 job15612 allowance15612 1 = true := by decide +kernel
private theorem e15612_2 : Tight.layer book15612 job15612 allowance15612 2 = true := by decide +kernel
private theorem e15612_3 : Tight.layer book15612 job15612 allowance15612 3 = true := by decide +kernel
private theorem e15612_4 : Tight.layer book15612 job15612 allowance15612 4 = true := by decide +kernel
private theorem e15612_5 : Tight.layer book15612 job15612 allowance15612 5 = true := by decide +kernel
private theorem e15612_6 : Tight.layer book15612 job15612 allowance15612 6 = true := by decide +kernel
private theorem e15612_7 : Tight.layer book15612 job15612 allowance15612 7 = true := by decide +kernel
private theorem e15612_8 : Tight.layer book15612 job15612 allowance15612 8 = true := by decide +kernel
private theorem e15612_9 : Tight.layer book15612 job15612 allowance15612 9 = true := by decide +kernel
private theorem e15612_10 : Tight.layer book15612 job15612 allowance15612 10 = true := by decide +kernel
private theorem e15612_11 : Tight.layer book15612 job15612 allowance15612 11 = true := by decide +kernel
private theorem e15612_12 : Tight.layer book15612 job15612 allowance15612 12 = true := by decide +kernel
private theorem e15612_13 : Tight.layer book15612 job15612 allowance15612 13 = true := by decide +kernel
private theorem e15612_14 : Tight.layer book15612 job15612 allowance15612 14 = true := by decide +kernel
private theorem e15612_15 : Tight.layer book15612 job15612 allowance15612 15 = true := by decide +kernel
private theorem e15612_16 : Tight.layer book15612 job15612 allowance15612 16 = true := by decide +kernel
private theorem e15612_17 : Tight.layer book15612 job15612 allowance15612 17 = true := by decide +kernel
private theorem e15612_18 : Tight.layer book15612 job15612 allowance15612 18 = true := by decide +kernel
private theorem e15612_19 : Tight.layer book15612 job15612 allowance15612 19 = true := by decide +kernel
private theorem e15612_20 : Tight.layer book15612 job15612 allowance15612 20 = true := by decide +kernel

theorem scan15612 : Tight.Scan book15612 job15612 allowance15612 :=
  ⟨e15612_0,e15612_1,e15612_2,e15612_3,e15612_4,e15612_5,e15612_6,e15612_7,e15612_8,e15612_9,e15612_10,e15612_11,e15612_12,e15612_13,e15612_14,e15612_15,e15612_16,e15612_17,e15612_18,e15612_19,e15612_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan15612
