import T22.ForceValOrder
import T22.ForceValSignLow0
import T22.ForceValIdentityLow0
namespace T22.ForceVal
open ForceBern.ValLow0
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000

theorem resultLow0 : low.Fixed 2 0 0 (low.spans 2) false :=
  low.first (Data.ordered (D := low) (s := (low.spans 2)) (m := false)
    (a := 2) (b := 0) (c := 0)
    (by intro i; fin_cases i <;> decide +kernel)
    (by decide : 0 < scale)
    identityLow0 ordered cone_ok)

end T22.ForceVal
