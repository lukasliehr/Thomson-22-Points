import T22.ForceValOrder
import T22.ForceValSignSeven0b
import T22.ForceValIdentitySeven0b
namespace T22.ForceVal
open ForceBern.ValSeven0b
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000

theorem resultSeven0b : seven.Fixed 2 0 0 ⟨475,795⟩ true :=
  seven.first (Data.ordered (D := seven) (s := ⟨475,795⟩) (m := true)
    (a := 2) (b := 0) (c := 0)
    (by intro i; fin_cases i <;> decide +kernel)
    (by decide : 0 < scale)
    identitySeven0b ordered cone_ok)

end T22.ForceVal
