import T22.FaceWideData258

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs258 : book258.rates.valid wideWitness258.q job258.mesh job258.rule := by decide +kernel
private theorem e258_0 : Tight.layer book258 job258 allowance258 0 = true := by decide +kernel
private theorem e258_1 : Tight.layer book258 job258 allowance258 1 = true := by decide +kernel
private theorem e258_2 : Tight.layer book258 job258 allowance258 2 = true := by decide +kernel
private theorem e258_3 : Tight.layer book258 job258 allowance258 3 = true := by decide +kernel
private theorem e258_4 : Tight.layer book258 job258 allowance258 4 = true := by decide +kernel
private theorem e258_5 : Tight.layer book258 job258 allowance258 5 = true := by decide +kernel
private theorem e258_6 : Tight.layer book258 job258 allowance258 6 = true := by decide +kernel
private theorem e258_7 : Tight.layer book258 job258 allowance258 7 = true := by decide +kernel
private theorem e258_8 : Tight.layer book258 job258 allowance258 8 = true := by decide +kernel
private theorem e258_9 : Tight.layer book258 job258 allowance258 9 = true := by decide +kernel
private theorem e258_10 : Tight.layer book258 job258 allowance258 10 = true := by decide +kernel
private theorem e258_11 : Tight.layer book258 job258 allowance258 11 = true := by decide +kernel
private theorem e258_12 : Tight.layer book258 job258 allowance258 12 = true := by decide +kernel
private theorem e258_13 : Tight.layer book258 job258 allowance258 13 = true := by decide +kernel
private theorem e258_14 : Tight.layer book258 job258 allowance258 14 = true := by decide +kernel
private theorem e258_15 : Tight.layer book258 job258 allowance258 15 = true := by decide +kernel
private theorem e258_16 : Tight.layer book258 job258 allowance258 16 = true := by decide +kernel
private theorem e258_17 : Tight.layer book258 job258 allowance258 17 = true := by decide +kernel
private theorem e258_18 : Tight.layer book258 job258 allowance258 18 = true := by decide +kernel
private theorem e258_19 : Tight.layer book258 job258 allowance258 19 = true := by decide +kernel
private theorem e258_20 : Tight.layer book258 job258 allowance258 20 = true := by decide +kernel

theorem scan258 : Tight.Scan book258 job258 allowance258 :=
  ⟨e258_0,e258_1,e258_2,e258_3,e258_4,e258_5,e258_6,e258_7,e258_8,e258_9,e258_10,e258_11,e258_12,e258_13,e258_14,e258_15,e258_16,e258_17,e258_18,e258_19,e258_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan258
