import T22.ForceValOrder
import T22.ForceValSignHigh1
import T22.ForceValIdentityHigh1
namespace T22.ForceVal
open ForceBern.ValHigh1
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000

theorem resultHigh1 : high.Fixed 2 0 1 (high.spans 2) false :=
  (Data.fixed (D := high) (s := (high.spans 2)) (m := false)
    (a := 2) (b := 0) (c := 1)
    (by intro i; fin_cases i <;> decide +kernel)
    (by decide : 0 < scale)
    identityHigh1 sign cone_ok)

end T22.ForceVal
