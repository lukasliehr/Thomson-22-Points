import T22.ForceValOrder
import T22.ForceValSignEight3
import T22.ForceValIdentityEight3
namespace T22.ForceVal
open ForceBern.ValEight3
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000

theorem resultEight3 : T22.Seven.eight.Fixed 1 1 1 (T22.Seven.eight.spans 2) false :=
  T22.Seven.eight.all_three (Data.ordered (D := T22.Seven.eight) (s := (T22.Seven.eight.spans 2)) (m := false)
    (a := 1) (b := 1) (c := 1)
    (by intro i; fin_cases i <;> decide +kernel)
    (by decide : 0 < scale)
    identityEight3 ordered cone_ok)

end T22.ForceVal

#print axioms T22.ForceVal.resultEight3
