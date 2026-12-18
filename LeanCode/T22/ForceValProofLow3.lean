import T22.ForceValOrder
import T22.ForceValSignLow3
import T22.ForceValIdentityLow3
namespace T22.ForceVal
open ForceBern.ValLow3
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000

theorem resultLow3 : low.Fixed 1 1 1 (low.spans 2) false :=
  low.all_three (Data.ordered (D := low) (s := (low.spans 2)) (m := false)
    (a := 1) (b := 1) (c := 1)
    (by intro i; fin_cases i <;> decide +kernel)
    (by decide : 0 < scale)
    identityLow3 ordered cone_ok)

end T22.ForceVal
