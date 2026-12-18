import T22.ForceValOrder
import T22.ForceValSignSeven3
import T22.ForceValIdentitySeven3
namespace T22.ForceVal
open ForceBern.ValSeven3
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000

theorem resultSeven3 : seven.Fixed 1 1 1 (seven.spans 2) false :=
  seven.all_three (Data.ordered (D := seven) (s := (seven.spans 2)) (m := false)
    (a := 1) (b := 1) (c := 1)
    (by intro i; fin_cases i <;> decide +kernel)
    (by decide : 0 < scale)
    identitySeven3 ordered cone_ok)

end T22.ForceVal
