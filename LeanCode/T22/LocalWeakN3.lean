import T22.LocalWeakPilot

namespace T22.Weak.Model
set_option maxHeartbeats 80000000
set_option maxRecDepth 20000
set_option Elab.async false

theorem g_size : cost g ≤ 2^59 := by decide +kernel
theorem e0_size : 25000000*cost e0 ≤ 2^56*140022 := by decide +kernel
theorem e0_eq : xs 140022 (kronVal h 3) (kronVal g 0) = kronVal e0 3 :=
  by decide +kernel

end T22.Weak.Model
