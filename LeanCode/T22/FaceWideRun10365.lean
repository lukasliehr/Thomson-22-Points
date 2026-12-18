import T22.FaceWideData10365

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs10365 : book10365.rates.valid wideWitness10365.q job10365.mesh job10365.rule := by decide +kernel
private theorem e10365_0 : Tight.layer book10365 job10365 allowance10365 0 = true := by decide +kernel
private theorem e10365_1 : Tight.layer book10365 job10365 allowance10365 1 = true := by decide +kernel
private theorem e10365_2 : Tight.layer book10365 job10365 allowance10365 2 = true := by decide +kernel
private theorem e10365_3 : Tight.layer book10365 job10365 allowance10365 3 = true := by decide +kernel
private theorem e10365_4 : Tight.layer book10365 job10365 allowance10365 4 = true := by decide +kernel
private theorem e10365_5 : Tight.layer book10365 job10365 allowance10365 5 = true := by decide +kernel
private theorem e10365_6 : Tight.layer book10365 job10365 allowance10365 6 = true := by decide +kernel
private theorem e10365_7 : Tight.layer book10365 job10365 allowance10365 7 = true := by decide +kernel
private theorem e10365_8 : Tight.layer book10365 job10365 allowance10365 8 = true := by decide +kernel
private theorem e10365_9 : Tight.layer book10365 job10365 allowance10365 9 = true := by decide +kernel
private theorem e10365_10 : Tight.layer book10365 job10365 allowance10365 10 = true := by decide +kernel
private theorem e10365_11 : Tight.layer book10365 job10365 allowance10365 11 = true := by decide +kernel
private theorem e10365_12 : Tight.layer book10365 job10365 allowance10365 12 = true := by decide +kernel
private theorem e10365_13 : Tight.layer book10365 job10365 allowance10365 13 = true := by decide +kernel
private theorem e10365_14 : Tight.layer book10365 job10365 allowance10365 14 = true := by decide +kernel
private theorem e10365_15 : Tight.layer book10365 job10365 allowance10365 15 = true := by decide +kernel
private theorem e10365_16 : Tight.layer book10365 job10365 allowance10365 16 = true := by decide +kernel
private theorem e10365_17 : Tight.layer book10365 job10365 allowance10365 17 = true := by decide +kernel
private theorem e10365_18 : Tight.layer book10365 job10365 allowance10365 18 = true := by decide +kernel
private theorem e10365_19 : Tight.layer book10365 job10365 allowance10365 19 = true := by decide +kernel
private theorem e10365_20 : Tight.layer book10365 job10365 allowance10365 20 = true := by decide +kernel

theorem scan10365 : Tight.Scan book10365 job10365 allowance10365 :=
  ⟨e10365_0,e10365_1,e10365_2,e10365_3,e10365_4,e10365_5,e10365_6,e10365_7,e10365_8,e10365_9,e10365_10,e10365_11,e10365_12,e10365_13,e10365_14,e10365_15,e10365_16,e10365_17,e10365_18,e10365_19,e10365_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan10365
