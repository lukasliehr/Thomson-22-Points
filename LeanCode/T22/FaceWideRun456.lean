import T22.FaceWideData456

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs456 : book456.rates.valid wideWitness456.q job456.mesh job456.rule := by decide +kernel
private theorem e456_0 : Tight.layer book456 job456 allowance456 0 = true := by decide +kernel
private theorem e456_1 : Tight.layer book456 job456 allowance456 1 = true := by decide +kernel
private theorem e456_2 : Tight.layer book456 job456 allowance456 2 = true := by decide +kernel
private theorem e456_3 : Tight.layer book456 job456 allowance456 3 = true := by decide +kernel
private theorem e456_4 : Tight.layer book456 job456 allowance456 4 = true := by decide +kernel
private theorem e456_5 : Tight.layer book456 job456 allowance456 5 = true := by decide +kernel
private theorem e456_6 : Tight.layer book456 job456 allowance456 6 = true := by decide +kernel
private theorem e456_7 : Tight.layer book456 job456 allowance456 7 = true := by decide +kernel
private theorem e456_8 : Tight.layer book456 job456 allowance456 8 = true := by decide +kernel
private theorem e456_9 : Tight.layer book456 job456 allowance456 9 = true := by decide +kernel
private theorem e456_10 : Tight.layer book456 job456 allowance456 10 = true := by decide +kernel
private theorem e456_11 : Tight.layer book456 job456 allowance456 11 = true := by decide +kernel
private theorem e456_12 : Tight.layer book456 job456 allowance456 12 = true := by decide +kernel
private theorem e456_13 : Tight.layer book456 job456 allowance456 13 = true := by decide +kernel
private theorem e456_14 : Tight.layer book456 job456 allowance456 14 = true := by decide +kernel
private theorem e456_15 : Tight.layer book456 job456 allowance456 15 = true := by decide +kernel
private theorem e456_16 : Tight.layer book456 job456 allowance456 16 = true := by decide +kernel
private theorem e456_17 : Tight.layer book456 job456 allowance456 17 = true := by decide +kernel
private theorem e456_18 : Tight.layer book456 job456 allowance456 18 = true := by decide +kernel
private theorem e456_19 : Tight.layer book456 job456 allowance456 19 = true := by decide +kernel
private theorem e456_20 : Tight.layer book456 job456 allowance456 20 = true := by decide +kernel

theorem scan456 : Tight.Scan book456 job456 allowance456 :=
  ⟨e456_0,e456_1,e456_2,e456_3,e456_4,e456_5,e456_6,e456_7,e456_8,e456_9,e456_10,e456_11,e456_12,e456_13,e456_14,e456_15,e456_16,e456_17,e456_18,e456_19,e456_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan456
