import T22.ForceValOrder
import T22.ForceValSignHigh0
import T22.ForceValIdentityHigh0
namespace T22.ForceVal
open ForceBern.ValHigh0
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000

theorem resultHigh0 : high.Fixed 2 0 0 (high.spans 2) false :=
  high.first (Data.ordered (D := high) (s := (high.spans 2)) (m := false)
    (a := 2) (b := 0) (c := 0)
    (by intro i; fin_cases i <;> decide +kernel)
    (by decide : 0 < scale)
    identityHigh0 ordered cone_ok)

end T22.ForceVal
