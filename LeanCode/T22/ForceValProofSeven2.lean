import T22.ForceValOrder
import T22.ForceValSignSeven2
import T22.ForceValIdentitySeven2
namespace T22.ForceVal
open ForceBern.ValSeven2
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000

theorem resultSeven2 : seven.Fixed 2 1 1 (seven.spans 2) false :=
  seven.first (Data.ordered (D := seven) (s := (seven.spans 2)) (m := false)
    (a := 2) (b := 1) (c := 1)
    (by intro i; fin_cases i <;> decide +kernel)
    (by decide : 0 < scale)
    identitySeven2 ordered cone_ok)

end T22.ForceVal
