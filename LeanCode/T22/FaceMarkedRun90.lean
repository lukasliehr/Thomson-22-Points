import T22.FaceMarkedOdd
import T22.FaceMarkedData90

namespace T22.Labelled.Seal.Marked.Piece
set_option maxHeartbeats 0
set_option maxRecDepth 65000
set_option Elab.async false

theorem costs90 : book90.rates.valid witness90.q job90.mesh job90.rule := by decide +kernel
private theorem p90_0 : Two.layer book90 job90 false 0 = true := by decide +kernel
private theorem p90_1 : Two.layer book90 job90 false 1 = true := by decide +kernel
private theorem p90_2 : Two.layer book90 job90 false 2 = true := by decide +kernel
private theorem p90_3 : Two.layer book90 job90 false 3 = true := by decide +kernel
private theorem p90_4 : Two.layer book90 job90 false 4 = true := by decide +kernel
private theorem p90_5 : Two.layer book90 job90 false 5 = true := by decide +kernel
private theorem p90_6 : Two.layer book90 job90 false 6 = true := by decide +kernel
private theorem p90_7 : Two.layer book90 job90 false 7 = true := by decide +kernel
private theorem p90_8 : Two.layer book90 job90 false 8 = true := by decide +kernel
private theorem p90_9 : Two.layer book90 job90 false 9 = true := by decide +kernel
private theorem p90_10 : Two.layer book90 job90 false 10 = true := by decide +kernel
private theorem p90_11 : Two.layer book90 job90 false 11 = true := by decide +kernel
private theorem p90_12 : Two.layer book90 job90 false 12 = true := by decide +kernel
private theorem p90_13 : Two.layer book90 job90 false 13 = true := by decide +kernel
private theorem p90_14 : Two.layer book90 job90 false 14 = true := by decide +kernel
private theorem p90_15 : Two.layer book90 job90 false 15 = true := by decide +kernel
private theorem p90_16 : Two.layer book90 job90 false 16 = true := by decide +kernel
private theorem p90_17 : Two.layer book90 job90 false 17 = true := by decide +kernel
private theorem p90_18 : Two.layer book90 job90 false 18 = true := by decide +kernel
private theorem p90_19 : Two.layer book90 job90 false 19 = true := by decide +kernel
private theorem p90_20 : Two.layer book90 job90 false 20 = true := by decide +kernel

theorem scan90 : Two.Scan book90 job90 false :=
  ⟨p90_0,p90_1,p90_2,p90_3,p90_4,p90_5,p90_6,p90_7,p90_8,p90_9,p90_10,p90_11,p90_12,p90_13,p90_14,p90_15,p90_16,p90_17,p90_18,p90_19,p90_20,trivial⟩
end T22.Labelled.Seal.Marked.Piece
#print axioms T22.Labelled.Seal.Marked.Piece.scan90
