import T22.FaceMarkedOdd
import T22.FaceMarkedData11

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs11 : book11.rates.valid witness11.q job11.mesh job11.rule := by decide +kernel
private theorem p11_0 : Two.layer book11 job11 false 0 = true := by decide +kernel
private theorem p11_1 : Two.layer book11 job11 false 1 = true := by decide +kernel
private theorem p11_2 : Two.layer book11 job11 false 2 = true := by decide +kernel
private theorem p11_3 : Two.layer book11 job11 false 3 = true := by decide +kernel
private theorem p11_4 : Two.layer book11 job11 false 4 = true := by decide +kernel
private theorem p11_5 : Two.layer book11 job11 false 5 = true := by decide +kernel
private theorem p11_6 : Two.layer book11 job11 false 6 = true := by decide +kernel
private theorem p11_7 : Two.layer book11 job11 false 7 = true := by decide +kernel
private theorem p11_8 : Two.layer book11 job11 false 8 = true := by decide +kernel
private theorem p11_9 : Two.layer book11 job11 false 9 = true := by decide +kernel
private theorem p11_10 : Two.layer book11 job11 false 10 = true := by decide +kernel
private theorem p11_11 : Two.layer book11 job11 false 11 = true := by decide +kernel
private theorem p11_12 : Two.layer book11 job11 false 12 = true := by decide +kernel
private theorem p11_13 : Two.layer book11 job11 false 13 = true := by decide +kernel
private theorem p11_14 : Two.layer book11 job11 false 14 = true := by decide +kernel
private theorem p11_15 : Two.layer book11 job11 false 15 = true := by decide +kernel
private theorem p11_16 : Two.layer book11 job11 false 16 = true := by decide +kernel
private theorem p11_17 : Two.layer book11 job11 false 17 = true := by decide +kernel
private theorem p11_18 : Two.layer book11 job11 false 18 = true := by decide +kernel
private theorem p11_19 : Two.layer book11 job11 false 19 = true := by decide +kernel
private theorem p11_20 : Two.layer book11 job11 false 20 = true := by decide +kernel

theorem scan11 : Two.Scan book11 job11 false :=
  ⟨p11_0,p11_1,p11_2,p11_3,p11_4,p11_5,p11_6,p11_7,p11_8,p11_9,p11_10,p11_11,p11_12,p11_13,p11_14,p11_15,p11_16,p11_17,p11_18,p11_19,p11_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan11
