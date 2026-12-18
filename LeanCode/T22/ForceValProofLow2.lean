import T22.ForceValOrder
import T22.ForceValSignLow2
import T22.ForceValIdentityLow2
namespace T22.ForceVal
open ForceBern.ValLow2
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000

theorem resultLow2 : low.Fixed 2 1 1 (low.spans 2) false :=
  low.first (Data.ordered (D := low) (s := (low.spans 2)) (m := false)
    (a := 2) (b := 1) (c := 1)
    (by intro i; fin_cases i <;> decide +kernel)
    (by decide : 0 < scale)
    identityLow2 ordered cone_ok)

end T22.ForceVal
