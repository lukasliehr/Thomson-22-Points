import T22.ForceValProofHigh0
import T22.ForceValProofHigh1
import T22.ForceValProofHigh2
import T22.ForceValProofHigh3

namespace T22.ForceVal
theorem high_valid : high.Valid where
  inv := high.inverse highRad
  radial := high.radial highRad
  both := high.from_fixed (a:=2) (b:=0) (c:=0) resultHigh0 (Or.inl rfl)
  first := high.from_fixed (a:=2) (b:=0) (c:=1) resultHigh1 (Or.inl rfl)
  neither := high.from_fixed (a:=2) (b:=1) (c:=1) resultHigh2 (Or.inl rfl)
  ordinary := high.from_fixed (a:=1) (b:=1) (c:=1) resultHigh3 (Or.inl rfl)
end T22.ForceVal
