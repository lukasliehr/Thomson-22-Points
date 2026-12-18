import T22.FaceWideData257

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs257 : book257.rates.valid wideWitness257.q job257.mesh job257.rule := by decide +kernel
private theorem e257_0 : Tight.layer book257 job257 allowance257 0 = true := by decide +kernel
private theorem e257_1 : Tight.layer book257 job257 allowance257 1 = true := by decide +kernel
private theorem e257_2 : Tight.layer book257 job257 allowance257 2 = true := by decide +kernel
private theorem e257_3 : Tight.layer book257 job257 allowance257 3 = true := by decide +kernel
private theorem e257_4 : Tight.layer book257 job257 allowance257 4 = true := by decide +kernel
private theorem e257_5 : Tight.layer book257 job257 allowance257 5 = true := by decide +kernel
private theorem e257_6 : Tight.layer book257 job257 allowance257 6 = true := by decide +kernel
private theorem e257_7 : Tight.layer book257 job257 allowance257 7 = true := by decide +kernel
private theorem e257_8 : Tight.layer book257 job257 allowance257 8 = true := by decide +kernel
private theorem e257_9 : Tight.layer book257 job257 allowance257 9 = true := by decide +kernel
private theorem e257_10 : Tight.layer book257 job257 allowance257 10 = true := by decide +kernel
private theorem e257_11 : Tight.layer book257 job257 allowance257 11 = true := by decide +kernel
private theorem e257_12 : Tight.layer book257 job257 allowance257 12 = true := by decide +kernel
private theorem e257_13 : Tight.layer book257 job257 allowance257 13 = true := by decide +kernel
private theorem e257_14 : Tight.layer book257 job257 allowance257 14 = true := by decide +kernel
private theorem e257_15 : Tight.layer book257 job257 allowance257 15 = true := by decide +kernel
private theorem e257_16 : Tight.layer book257 job257 allowance257 16 = true := by decide +kernel
private theorem e257_17 : Tight.layer book257 job257 allowance257 17 = true := by decide +kernel
private theorem e257_18 : Tight.layer book257 job257 allowance257 18 = true := by decide +kernel
private theorem e257_19 : Tight.layer book257 job257 allowance257 19 = true := by decide +kernel
private theorem e257_20 : Tight.layer book257 job257 allowance257 20 = true := by decide +kernel

theorem scan257 : Tight.Scan book257 job257 allowance257 :=
  ⟨e257_0,e257_1,e257_2,e257_3,e257_4,e257_5,e257_6,e257_7,e257_8,e257_9,e257_10,e257_11,e257_12,e257_13,e257_14,e257_15,e257_16,e257_17,e257_18,e257_19,e257_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan257
