import T22.ForceValOrder
import T22.ForceValSignSeven1
import T22.ForceValIdentitySeven1
namespace T22.ForceVal
open ForceBern.ValSeven1
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000

theorem resultSeven1 : seven.Fixed 2 0 1 (seven.spans 2) false :=
  (Data.fixed (D := seven) (s := (seven.spans 2)) (m := false)
    (a := 2) (b := 0) (c := 1)
    (by intro i; fin_cases i <;> decide +kernel)
    (by decide : 0 < scale)
    identitySeven1 sign cone_ok)

end T22.ForceVal
