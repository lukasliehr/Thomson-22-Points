import T22.ForceValOrder
import T22.ForceValSignLow1
import T22.ForceValIdentityLow1
namespace T22.ForceVal
open ForceBern.ValLow1
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000

theorem resultLow1 : low.Fixed 2 0 1 (low.spans 2) false :=
  (Data.fixed (D := low) (s := (low.spans 2)) (m := false)
    (a := 2) (b := 0) (c := 1)
    (by intro i; fin_cases i <;> decide +kernel)
    (by decide : 0 < scale)
    identityLow1 sign cone_ok)

end T22.ForceVal
