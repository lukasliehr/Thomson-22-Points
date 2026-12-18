import T22.ForceValProofSeven0a
import T22.ForceValProofSeven0b
import T22.ForceValProofSeven1
import T22.ForceValProofSeven2
import T22.ForceValProofSeven3

namespace T22.ForceVal
theorem seven_valid : seven.Valid where
  inv := seven.inverse sevenRad
  radial := seven.radial sevenRad
  both := seven.from_both resultSeven0a resultSeven0b rfl
  first := seven.from_fixed (a:=2) (b:=0) (c:=1) resultSeven1 (Or.inr (by decide))
  neither := seven.from_fixed (a:=2) (b:=1) (c:=1) resultSeven2 (Or.inr (by decide))
  ordinary := seven.from_fixed (a:=1) (b:=1) (c:=1) resultSeven3 (Or.inr (by decide))
end T22.ForceVal
