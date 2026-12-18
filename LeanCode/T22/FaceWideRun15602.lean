import T22.FaceWideData15602

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs15602 : book15602.rates.valid wideWitness15602.q job15602.mesh job15602.rule := by decide +kernel
private theorem e15602_0 : Tight.layer book15602 job15602 allowance15602 0 = true := by decide +kernel
private theorem e15602_1 : Tight.layer book15602 job15602 allowance15602 1 = true := by decide +kernel
private theorem e15602_2 : Tight.layer book15602 job15602 allowance15602 2 = true := by decide +kernel
private theorem e15602_3 : Tight.layer book15602 job15602 allowance15602 3 = true := by decide +kernel
private theorem e15602_4 : Tight.layer book15602 job15602 allowance15602 4 = true := by decide +kernel
private theorem e15602_5 : Tight.layer book15602 job15602 allowance15602 5 = true := by decide +kernel
private theorem e15602_6 : Tight.layer book15602 job15602 allowance15602 6 = true := by decide +kernel
private theorem e15602_7 : Tight.layer book15602 job15602 allowance15602 7 = true := by decide +kernel
private theorem e15602_8 : Tight.layer book15602 job15602 allowance15602 8 = true := by decide +kernel
private theorem e15602_9 : Tight.layer book15602 job15602 allowance15602 9 = true := by decide +kernel
private theorem e15602_10 : Tight.layer book15602 job15602 allowance15602 10 = true := by decide +kernel
private theorem e15602_11 : Tight.layer book15602 job15602 allowance15602 11 = true := by decide +kernel
private theorem e15602_12 : Tight.layer book15602 job15602 allowance15602 12 = true := by decide +kernel
private theorem e15602_13 : Tight.layer book15602 job15602 allowance15602 13 = true := by decide +kernel
private theorem e15602_14 : Tight.layer book15602 job15602 allowance15602 14 = true := by decide +kernel
private theorem e15602_15 : Tight.layer book15602 job15602 allowance15602 15 = true := by decide +kernel
private theorem e15602_16 : Tight.layer book15602 job15602 allowance15602 16 = true := by decide +kernel
private theorem e15602_17 : Tight.layer book15602 job15602 allowance15602 17 = true := by decide +kernel
private theorem e15602_18 : Tight.layer book15602 job15602 allowance15602 18 = true := by decide +kernel
private theorem e15602_19 : Tight.layer book15602 job15602 allowance15602 19 = true := by decide +kernel
private theorem e15602_20 : Tight.layer book15602 job15602 allowance15602 20 = true := by decide +kernel

theorem scan15602 : Tight.Scan book15602 job15602 allowance15602 :=
  ⟨e15602_0,e15602_1,e15602_2,e15602_3,e15602_4,e15602_5,e15602_6,e15602_7,e15602_8,e15602_9,e15602_10,e15602_11,e15602_12,e15602_13,e15602_14,e15602_15,e15602_16,e15602_17,e15602_18,e15602_19,e15602_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan15602
