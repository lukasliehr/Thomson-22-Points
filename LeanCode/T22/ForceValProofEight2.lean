import T22.ForceValOrder
import T22.ForceValSignEight2
import T22.ForceValIdentityEight2
namespace T22.ForceVal
open ForceBern.ValEight2
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000

theorem resultEight2 : T22.Seven.eight.Fixed 2 1 1 (T22.Seven.eight.spans 2) false :=
  T22.Seven.eight.first (Data.ordered (D := T22.Seven.eight) (s := (T22.Seven.eight.spans 2)) (m := false)
    (a := 2) (b := 1) (c := 1)
    (by intro i; fin_cases i <;> decide +kernel)
    (by decide : 0 < scale)
    identityEight2 ordered cone_ok)

end T22.ForceVal

#print axioms T22.ForceVal.resultEight2
