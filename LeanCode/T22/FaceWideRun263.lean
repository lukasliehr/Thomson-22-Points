import T22.FaceWideData263

namespace T22.Labelled.Seal.Marked.Band
open Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs263 : book263.rates.valid wideWitness263.q job263.mesh job263.rule := by decide +kernel
private theorem e263_0 : layer book263 job263 allowance263 0 = true := by decide +kernel
private theorem e263_1 : layer book263 job263 allowance263 1 = true := by decide +kernel
private theorem e263_2 : layer book263 job263 allowance263 2 = true := by decide +kernel
private theorem e263_3 : layer book263 job263 allowance263 3 = true := by decide +kernel
private theorem e263_4 : layer book263 job263 allowance263 4 = true := by decide +kernel
private theorem e263_5 : layer book263 job263 allowance263 5 = true := by decide +kernel
private theorem e263_6 : layer book263 job263 allowance263 6 = true := by decide +kernel
private theorem e263_7 : layer book263 job263 allowance263 7 = true := by decide +kernel
private theorem e263_8 : layer book263 job263 allowance263 8 = true := by decide +kernel
private theorem e263_9 : layer book263 job263 allowance263 9 = true := by decide +kernel
private theorem e263_10 : layer book263 job263 allowance263 10 = true := by decide +kernel
private theorem e263_11 : layer book263 job263 allowance263 11 = true := by decide +kernel
private theorem e263_12 : layer book263 job263 allowance263 12 = true := by decide +kernel
private theorem e263_13 : layer book263 job263 allowance263 13 = true := by decide +kernel
private theorem e263_14 : layer book263 job263 allowance263 14 = true := by decide +kernel
private theorem e263_15 : layer book263 job263 allowance263 15 = true := by decide +kernel
private theorem e263_16 : layer book263 job263 allowance263 16 = true := by decide +kernel
private theorem e263_17 : layer book263 job263 allowance263 17 = true := by decide +kernel
private theorem e263_18 : layer book263 job263 allowance263 18 = true := by decide +kernel
private theorem e263_19 : layer book263 job263 allowance263 19 = true := by decide +kernel
private theorem e263_20 : layer book263 job263 allowance263 20 = true := by decide +kernel

theorem scan263 : Scan book263 job263 allowance263 :=
  ⟨e263_0,e263_1,e263_2,e263_3,e263_4,e263_5,e263_6,e263_7,e263_8,e263_9,e263_10,e263_11,e263_12,e263_13,e263_14,e263_15,e263_16,e263_17,e263_18,e263_19,e263_20,trivial⟩
end T22.Labelled.Seal.Marked.Band
#print axioms T22.Labelled.Seal.Marked.Band.scan263
