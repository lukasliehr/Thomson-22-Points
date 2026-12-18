import T22.FaceWideData15325

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs15325 : book15325.rates.valid wideWitness15325.q job15325.mesh job15325.rule := by decide +kernel
private theorem e15325_0 : Tight.layer book15325 job15325 allowance15325 0 = true := by decide +kernel
private theorem e15325_1 : Tight.layer book15325 job15325 allowance15325 1 = true := by decide +kernel
private theorem e15325_2 : Tight.layer book15325 job15325 allowance15325 2 = true := by decide +kernel
private theorem e15325_3 : Tight.layer book15325 job15325 allowance15325 3 = true := by decide +kernel
private theorem e15325_4 : Tight.layer book15325 job15325 allowance15325 4 = true := by decide +kernel
private theorem e15325_5 : Tight.layer book15325 job15325 allowance15325 5 = true := by decide +kernel
private theorem e15325_6 : Tight.layer book15325 job15325 allowance15325 6 = true := by decide +kernel
private theorem e15325_7 : Tight.layer book15325 job15325 allowance15325 7 = true := by decide +kernel
private theorem e15325_8 : Tight.layer book15325 job15325 allowance15325 8 = true := by decide +kernel
private theorem e15325_9 : Tight.layer book15325 job15325 allowance15325 9 = true := by decide +kernel
private theorem e15325_10 : Tight.layer book15325 job15325 allowance15325 10 = true := by decide +kernel
private theorem e15325_11 : Tight.layer book15325 job15325 allowance15325 11 = true := by decide +kernel
private theorem e15325_12 : Tight.layer book15325 job15325 allowance15325 12 = true := by decide +kernel
private theorem e15325_13 : Tight.layer book15325 job15325 allowance15325 13 = true := by decide +kernel
private theorem e15325_14 : Tight.layer book15325 job15325 allowance15325 14 = true := by decide +kernel
private theorem e15325_15 : Tight.layer book15325 job15325 allowance15325 15 = true := by decide +kernel
private theorem e15325_16 : Tight.layer book15325 job15325 allowance15325 16 = true := by decide +kernel
private theorem e15325_17 : Tight.layer book15325 job15325 allowance15325 17 = true := by decide +kernel
private theorem e15325_18 : Tight.layer book15325 job15325 allowance15325 18 = true := by decide +kernel
private theorem e15325_19 : Tight.layer book15325 job15325 allowance15325 19 = true := by decide +kernel
private theorem e15325_20 : Tight.layer book15325 job15325 allowance15325 20 = true := by decide +kernel

theorem scan15325 : Tight.Scan book15325 job15325 allowance15325 :=
  ⟨e15325_0,e15325_1,e15325_2,e15325_3,e15325_4,e15325_5,e15325_6,e15325_7,e15325_8,e15325_9,e15325_10,e15325_11,e15325_12,e15325_13,e15325_14,e15325_15,e15325_16,e15325_17,e15325_18,e15325_19,e15325_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan15325
