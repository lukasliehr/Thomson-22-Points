import T22.ForceValProofLow0
import T22.ForceValProofLow1
import T22.ForceValProofLow2
import T22.ForceValProofLow3

namespace T22.ForceVal
theorem low_valid : low.Valid where
  inv := low.inverse lowRad
  radial := low.radial lowRad
  both := low.from_fixed (a:=2) (b:=0) (c:=0) resultLow0 (Or.inl rfl)
  first := low.from_fixed (a:=2) (b:=0) (c:=1) resultLow1 (Or.inl rfl)
  neither := low.from_fixed (a:=2) (b:=1) (c:=1) resultLow2 (Or.inl rfl)
  ordinary := low.from_fixed (a:=1) (b:=1) (c:=1) resultLow3 (Or.inl rfl)
end T22.ForceVal
