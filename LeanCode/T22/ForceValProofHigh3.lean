import T22.ForceValOrder
import T22.ForceValSignHigh3
import T22.ForceValIdentityHigh3
namespace T22.ForceVal
open ForceBern.ValHigh3
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000

theorem resultHigh3 : high.Fixed 1 1 1 (high.spans 2) false :=
  high.all_three (Data.ordered (D := high) (s := (high.spans 2)) (m := false)
    (a := 1) (b := 1) (c := 1)
    (by intro i; fin_cases i <;> decide +kernel)
    (by decide : 0 < scale)
    identityHigh3 ordered cone_ok)

end T22.ForceVal
