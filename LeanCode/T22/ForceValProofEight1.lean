import T22.ForceValOrder
import T22.ForceValSignEight1
import T22.ForceValIdentityEight1
namespace T22.ForceVal
open ForceBern.ValEight1
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000

theorem resultEight1 : T22.Seven.eight.Fixed 2 0 1 (T22.Seven.eight.spans 2) false :=
  (Data.fixed (D := T22.Seven.eight) (s := (T22.Seven.eight.spans 2)) (m := false)
    (a := 2) (b := 0) (c := 1)
    (by intro i; fin_cases i <;> decide +kernel)
    (by decide : 0 < scale)
    identityEight1 sign cone_ok)

end T22.ForceVal

#print axioms T22.ForceVal.resultEight1
