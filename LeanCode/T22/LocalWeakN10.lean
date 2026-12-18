import T22.LocalWeakPilot
import T22.LocalWeakRaw

namespace T22.Weak.Model
set_option maxHeartbeats 80000000
set_option maxRecDepth 20000
set_option Elab.async false

theorem change1_size : 12500000*cost change1 ≤ 2^56 := by decide +kernel
theorem change1_eq : kronVal f 3 - 16*direct true = kronVal change1 3 :=
  by decide +kernel

end T22.Weak.Model
