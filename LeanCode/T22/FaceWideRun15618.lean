import T22.FaceWideData15618

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs15618 : book15618.rates.valid wideWitness15618.q job15618.mesh job15618.rule := by decide +kernel
private theorem e15618_0 : Tight.layer book15618 job15618 allowance15618 0 = true := by decide +kernel
private theorem e15618_1 : Tight.layer book15618 job15618 allowance15618 1 = true := by decide +kernel
private theorem e15618_2 : Tight.layer book15618 job15618 allowance15618 2 = true := by decide +kernel
private theorem e15618_3 : Tight.layer book15618 job15618 allowance15618 3 = true := by decide +kernel
private theorem e15618_4 : Tight.layer book15618 job15618 allowance15618 4 = true := by decide +kernel
private theorem e15618_5 : Tight.layer book15618 job15618 allowance15618 5 = true := by decide +kernel
private theorem e15618_6 : Tight.layer book15618 job15618 allowance15618 6 = true := by decide +kernel
private theorem e15618_7 : Tight.layer book15618 job15618 allowance15618 7 = true := by decide +kernel
private theorem e15618_8 : Tight.layer book15618 job15618 allowance15618 8 = true := by decide +kernel
private theorem e15618_9 : Tight.layer book15618 job15618 allowance15618 9 = true := by decide +kernel
private theorem e15618_10 : Tight.layer book15618 job15618 allowance15618 10 = true := by decide +kernel
private theorem e15618_11 : Tight.layer book15618 job15618 allowance15618 11 = true := by decide +kernel
private theorem e15618_12 : Tight.layer book15618 job15618 allowance15618 12 = true := by decide +kernel
private theorem e15618_13 : Tight.layer book15618 job15618 allowance15618 13 = true := by decide +kernel
private theorem e15618_14 : Tight.layer book15618 job15618 allowance15618 14 = true := by decide +kernel
private theorem e15618_15 : Tight.layer book15618 job15618 allowance15618 15 = true := by decide +kernel
private theorem e15618_16 : Tight.layer book15618 job15618 allowance15618 16 = true := by decide +kernel
private theorem e15618_17 : Tight.layer book15618 job15618 allowance15618 17 = true := by decide +kernel
private theorem e15618_18 : Tight.layer book15618 job15618 allowance15618 18 = true := by decide +kernel
private theorem e15618_19 : Tight.layer book15618 job15618 allowance15618 19 = true := by decide +kernel
private theorem e15618_20 : Tight.layer book15618 job15618 allowance15618 20 = true := by decide +kernel

theorem scan15618 : Tight.Scan book15618 job15618 allowance15618 :=
  ⟨e15618_0,e15618_1,e15618_2,e15618_3,e15618_4,e15618_5,e15618_6,e15618_7,e15618_8,e15618_9,e15618_10,e15618_11,e15618_12,e15618_13,e15618_14,e15618_15,e15618_16,e15618_17,e15618_18,e15618_19,e15618_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan15618
