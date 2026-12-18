import T22.ForceValOrder
import T22.ForceValSignSeven0a
import T22.ForceValIdentitySeven0a
namespace T22.ForceVal
open ForceBern.ValSeven0a
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000

theorem resultSeven0a : seven.Fixed 2 0 0 ⟨-1000,475⟩ false :=
  seven.first (Data.ordered (D := seven) (s := ⟨-1000,475⟩) (m := false)
    (a := 2) (b := 0) (c := 0)
    (by intro i; fin_cases i <;> decide +kernel)
    (by decide : 0 < scale)
    identitySeven0a ordered cone_ok)

end T22.ForceVal
