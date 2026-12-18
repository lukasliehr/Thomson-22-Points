import T22.FaceMarkedOdd
import T22.FaceMarkedData21

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs21 : book21.rates.valid witness21.q job21.mesh job21.rule := by decide +kernel
private theorem p21_0 : Two.layer book21 job21 false 0 = true := by decide +kernel
private theorem p21_1 : Two.layer book21 job21 false 1 = true := by decide +kernel
private theorem p21_2 : Two.layer book21 job21 false 2 = true := by decide +kernel
private theorem p21_3 : Two.layer book21 job21 false 3 = true := by decide +kernel
private theorem p21_4 : Two.layer book21 job21 false 4 = true := by decide +kernel
private theorem p21_5 : Two.layer book21 job21 false 5 = true := by decide +kernel
private theorem p21_6 : Two.layer book21 job21 false 6 = true := by decide +kernel
private theorem p21_7 : Two.layer book21 job21 false 7 = true := by decide +kernel
private theorem p21_8 : Two.layer book21 job21 false 8 = true := by decide +kernel
private theorem p21_9 : Two.layer book21 job21 false 9 = true := by decide +kernel
private theorem p21_10 : Two.layer book21 job21 false 10 = true := by decide +kernel
private theorem p21_11 : Two.layer book21 job21 false 11 = true := by decide +kernel
private theorem p21_12 : Two.layer book21 job21 false 12 = true := by decide +kernel
private theorem p21_13 : Two.layer book21 job21 false 13 = true := by decide +kernel
private theorem p21_14 : Two.layer book21 job21 false 14 = true := by decide +kernel
private theorem p21_15 : Two.layer book21 job21 false 15 = true := by decide +kernel
private theorem p21_16 : Two.layer book21 job21 false 16 = true := by decide +kernel
private theorem p21_17 : Two.layer book21 job21 false 17 = true := by decide +kernel
private theorem p21_18 : Two.layer book21 job21 false 18 = true := by decide +kernel
private theorem p21_19 : Two.layer book21 job21 false 19 = true := by decide +kernel
private theorem p21_20 : Two.layer book21 job21 false 20 = true := by decide +kernel

theorem scan21 : Two.Scan book21 job21 false :=
  ⟨p21_0,p21_1,p21_2,p21_3,p21_4,p21_5,p21_6,p21_7,p21_8,p21_9,p21_10,p21_11,p21_12,p21_13,p21_14,p21_15,p21_16,p21_17,p21_18,p21_19,p21_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan21
