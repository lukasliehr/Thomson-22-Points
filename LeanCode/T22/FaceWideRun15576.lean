import T22.FaceWideData15576

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs15576 : book15576.rates.valid wideWitness15576.q job15576.mesh job15576.rule := by decide +kernel
private theorem e15576_0 : Tight.layer book15576 job15576 allowance15576 0 = true := by decide +kernel
private theorem e15576_1 : Tight.layer book15576 job15576 allowance15576 1 = true := by decide +kernel
private theorem e15576_2 : Tight.layer book15576 job15576 allowance15576 2 = true := by decide +kernel
private theorem e15576_3 : Tight.layer book15576 job15576 allowance15576 3 = true := by decide +kernel
private theorem e15576_4 : Tight.layer book15576 job15576 allowance15576 4 = true := by decide +kernel
private theorem e15576_5 : Tight.layer book15576 job15576 allowance15576 5 = true := by decide +kernel
private theorem e15576_6 : Tight.layer book15576 job15576 allowance15576 6 = true := by decide +kernel
private theorem e15576_7 : Tight.layer book15576 job15576 allowance15576 7 = true := by decide +kernel
private theorem e15576_8 : Tight.layer book15576 job15576 allowance15576 8 = true := by decide +kernel
private theorem e15576_9 : Tight.layer book15576 job15576 allowance15576 9 = true := by decide +kernel
private theorem e15576_10 : Tight.layer book15576 job15576 allowance15576 10 = true := by decide +kernel
private theorem e15576_11 : Tight.layer book15576 job15576 allowance15576 11 = true := by decide +kernel
private theorem e15576_12 : Tight.layer book15576 job15576 allowance15576 12 = true := by decide +kernel
private theorem e15576_13 : Tight.layer book15576 job15576 allowance15576 13 = true := by decide +kernel
private theorem e15576_14 : Tight.layer book15576 job15576 allowance15576 14 = true := by decide +kernel
private theorem e15576_15 : Tight.layer book15576 job15576 allowance15576 15 = true := by decide +kernel
private theorem e15576_16 : Tight.layer book15576 job15576 allowance15576 16 = true := by decide +kernel
private theorem e15576_17 : Tight.layer book15576 job15576 allowance15576 17 = true := by decide +kernel
private theorem e15576_18 : Tight.layer book15576 job15576 allowance15576 18 = true := by decide +kernel
private theorem e15576_19 : Tight.layer book15576 job15576 allowance15576 19 = true := by decide +kernel
private theorem e15576_20 : Tight.layer book15576 job15576 allowance15576 20 = true := by decide +kernel

theorem scan15576 : Tight.Scan book15576 job15576 allowance15576 :=
  ⟨e15576_0,e15576_1,e15576_2,e15576_3,e15576_4,e15576_5,e15576_6,e15576_7,e15576_8,e15576_9,e15576_10,e15576_11,e15576_12,e15576_13,e15576_14,e15576_15,e15576_16,e15576_17,e15576_18,e15576_19,e15576_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan15576
