import T22.ForceValOrder
import T22.ForceValSignHigh2
import T22.ForceValIdentityHigh2
namespace T22.ForceVal
open ForceBern.ValHigh2
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000

theorem resultHigh2 : high.Fixed 2 1 1 (high.spans 2) false :=
  high.first (Data.ordered (D := high) (s := (high.spans 2)) (m := false)
    (a := 2) (b := 1) (c := 1)
    (by intro i; fin_cases i <;> decide +kernel)
    (by decide : 0 < scale)
    identityHigh2 ordered cone_ok)

end T22.ForceVal
