import T22.FaceWideData442

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs442 : book442.rates.valid wideWitness442.q job442.mesh job442.rule := by decide +kernel
private theorem e442_0 : Tight.layer book442 job442 allowance442 0 = true := by decide +kernel
private theorem e442_1 : Tight.layer book442 job442 allowance442 1 = true := by decide +kernel
private theorem e442_2 : Tight.layer book442 job442 allowance442 2 = true := by decide +kernel
private theorem e442_3 : Tight.layer book442 job442 allowance442 3 = true := by decide +kernel
private theorem e442_4 : Tight.layer book442 job442 allowance442 4 = true := by decide +kernel
private theorem e442_5 : Tight.layer book442 job442 allowance442 5 = true := by decide +kernel
private theorem e442_6 : Tight.layer book442 job442 allowance442 6 = true := by decide +kernel
private theorem e442_7 : Tight.layer book442 job442 allowance442 7 = true := by decide +kernel
private theorem e442_8 : Tight.layer book442 job442 allowance442 8 = true := by decide +kernel
private theorem e442_9 : Tight.layer book442 job442 allowance442 9 = true := by decide +kernel
private theorem e442_10 : Tight.layer book442 job442 allowance442 10 = true := by decide +kernel
private theorem e442_11 : Tight.layer book442 job442 allowance442 11 = true := by decide +kernel
private theorem e442_12 : Tight.layer book442 job442 allowance442 12 = true := by decide +kernel
private theorem e442_13 : Tight.layer book442 job442 allowance442 13 = true := by decide +kernel
private theorem e442_14 : Tight.layer book442 job442 allowance442 14 = true := by decide +kernel
private theorem e442_15 : Tight.layer book442 job442 allowance442 15 = true := by decide +kernel
private theorem e442_16 : Tight.layer book442 job442 allowance442 16 = true := by decide +kernel
private theorem e442_17 : Tight.layer book442 job442 allowance442 17 = true := by decide +kernel
private theorem e442_18 : Tight.layer book442 job442 allowance442 18 = true := by decide +kernel
private theorem e442_19 : Tight.layer book442 job442 allowance442 19 = true := by decide +kernel
private theorem e442_20 : Tight.layer book442 job442 allowance442 20 = true := by decide +kernel

theorem scan442 : Tight.Scan book442 job442 allowance442 :=
  ⟨e442_0,e442_1,e442_2,e442_3,e442_4,e442_5,e442_6,e442_7,e442_8,e442_9,e442_10,e442_11,e442_12,e442_13,e442_14,e442_15,e442_16,e442_17,e442_18,e442_19,e442_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan442
