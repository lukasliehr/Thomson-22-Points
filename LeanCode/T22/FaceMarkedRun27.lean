import T22.FaceMarkedSpeed
import T22.FaceMarkedData27

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs27 : book27.rates.valid witness27.q job27.mesh job27.rule := by decide +kernel
private theorem p27_0 : Swift.layer book27 job27 false 0 = true := by decide +kernel
private theorem p27_1 : Swift.layer book27 job27 false 1 = true := by decide +kernel
private theorem p27_2 : Swift.layer book27 job27 false 2 = true := by decide +kernel
private theorem p27_3 : Swift.layer book27 job27 false 3 = true := by decide +kernel
private theorem p27_4 : Swift.layer book27 job27 false 4 = true := by decide +kernel
private theorem p27_5 : Swift.layer book27 job27 false 5 = true := by decide +kernel
private theorem p27_6 : Swift.layer book27 job27 false 6 = true := by decide +kernel
private theorem p27_7 : Swift.layer book27 job27 false 7 = true := by decide +kernel
private theorem p27_8 : Swift.layer book27 job27 false 8 = true := by decide +kernel
private theorem p27_9 : Swift.layer book27 job27 false 9 = true := by decide +kernel
private theorem p27_10 : Swift.layer book27 job27 false 10 = true := by decide +kernel
private theorem p27_11 : Swift.layer book27 job27 false 11 = true := by decide +kernel
private theorem p27_12 : Swift.layer book27 job27 false 12 = true := by decide +kernel
private theorem p27_13 : Swift.layer book27 job27 false 13 = true := by decide +kernel
private theorem p27_14 : Swift.layer book27 job27 false 14 = true := by decide +kernel
private theorem p27_15 : Swift.layer book27 job27 false 15 = true := by decide +kernel
private theorem p27_16 : Swift.layer book27 job27 false 16 = true := by decide +kernel
private theorem p27_17 : Swift.layer book27 job27 false 17 = true := by decide +kernel
private theorem p27_18 : Swift.layer book27 job27 false 18 = true := by decide +kernel
private theorem p27_19 : Swift.layer book27 job27 false 19 = true := by decide +kernel
private theorem p27_20 : Swift.layer book27 job27 false 20 = true := by decide +kernel

theorem scan27 : Swift.Scan book27 job27 false :=
  ⟨p27_0,p27_1,p27_2,p27_3,p27_4,p27_5,p27_6,p27_7,p27_8,p27_9,p27_10,p27_11,p27_12,p27_13,p27_14,p27_15,p27_16,p27_17,p27_18,p27_19,p27_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan27
