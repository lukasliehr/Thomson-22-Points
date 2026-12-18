import T22.ForceValProofEight1
import T22.ForceValProofEight2
import T22.ForceValProofEight3

namespace T22.Seven
open ForceVal
theorem other1 : eight.Checked 2 0 1 :=
  eight.from_fixed (a:=2) (b:=0) (c:=1) resultEight1 (Or.inl rfl)
theorem other2 : eight.Checked 2 1 1 :=
  eight.from_fixed (a:=2) (b:=1) (c:=1) resultEight2 (Or.inl rfl)
theorem other3 : eight.Checked 1 1 1 :=
  eight.from_fixed (a:=1) (b:=1) (c:=1) resultEight3 (Or.inl rfl)
#print axioms other1
#print axioms other2
#print axioms other3
end T22.Seven
